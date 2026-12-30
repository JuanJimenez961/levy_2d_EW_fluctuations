import NonlinearEW.OrderedRestriction
import NonlinearEW.OrderedBand

/-!
# Lower cutoff removal for masked heat series

A positive lower cutoff retains exactly a subdomain of the limiting
deterministic chaos. Each row stabilizes as the cutoff decreases.
The stochastic convergence is in L², independently of any rate in L¹.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}
variable {φ : (Fin d → ℝ) → ℝ}
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
variable {κ G L T : ℝ} {e : Ends}

lemma heat_row_restriction (β L s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (hb : 0 ≤ b) (n : ℕ) (p : Path (Fin d → ℝ)) :
    (∀ q, heatProduct (weight β b L) s g n q p = heatProduct (weight β 0 L) s g n q p) ∨
      (∀ q, heatProduct (weight β b L) s g n q p = 0) := by
  induction n generalizing p with
  | zero => exact Or.inl fun _ => rfl
  | succ n ih =>
    by_cases hz : b < (p 0).2.2
    · rcases ih (rest p) with he | he
      · left
        intro q
        simp only [heatProduct,he,link,weight,indicator,Set.mem_Ioc,hz,hb.trans_lt hz]
      · right
        intro q
        rw [heatProduct,he,mul_zero]
    · right
      intro q
      simp [heatProduct,link,weight,hz]

lemma heat_row_eventually (β L s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (p : Path (Fin d → ℝ)) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ q, heatProduct (weight β b L) s g n q p =
      heatProduct (weight β 0 L) s g n q p := by
  induction n generalizing p with
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | succ n ih =>
    by_cases hz : 0 < (p 0).2.2
    · filter_upwards [ih (rest p),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)] with b he hb
      intro q
      simp only [heatProduct,he,link,weight,indicator,Set.mem_Ioc,hz,show b < (p 0).2.2 from hb]
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have h : ¬ b < (p 0).2.2 := fun e => hz ((show 0 < b from hb).trans e)
      intro q
      simp [heatProduct,link,weight,hz,h]

lemma retains_point (hb : 0 ≤ b) (q : ℝ × (Fin d → ℝ)) :
    Retains (maskedKernel (weight β 0 L) s g χ q) (maskedKernel (weight β b L) s g χ q) := by
  refine ⟨rfl,fun n p => ?_⟩
  rcases heat_row_restriction β L s g hb (n+1) p with he | he
  · left
    simp only [maskedKernel,heatKernel,he]
  · right
    simp only [maskedKernel,heatKernel,he,ENNReal.toReal_zero,mul_zero]

lemma retains_spatial (hb : 0 ≤ b) :
    Retains (maskedSpatialKernel (weight β 0 L) s g χ t φ)
      (maskedSpatialKernel (weight β b L) s g χ t φ) := by
  refine ⟨rfl,fun n p => ?_⟩
  rcases heat_row_restriction β L s g hb (n+1) p with he | he
  · left
    simp only [maskedSpatialKernel,spatialKernel,heatKernel,he]
  · right
    simp only [maskedSpatialKernel,spatialKernel,heatKernel,he,ENNReal.toReal_zero,
      mul_zero,integral_zero]

theorem masked_limit (hN : SatisfiesMecke N P (intensity d α))
    (hg : IsHarmonic heat volume s g) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (ha : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hχ : Mask χ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1)
    (h₂ : SecondSeries (intensity d α) q.1 (maskedKernel (weight β 0 L) s g χ q)) :
    Tendsto (fun b => eLpNorm
      ((fun ω => masked α (weight β b L) s g χ q (N ω)) - h₂.value hN) 2 P)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply h₂.chaos_tendsto hN (A:=fun b => maskedKernel (weight β b L) s g χ q)
  · filter_upwards [Ioc_mem_nhdsGT hL] with b hb
    exact (band_heatData hg hf ha hβ hb.1 hb.2).masked_first hχ q hq
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact retains_point (show 0 < b from hb).le q
  · intro n p
    filter_upwards [heat_row_eventually β L s g n p] with b hb
    simp only [maskedKernel,heatKernel,hb]

theorem maskedSpatial_limit (hN : SatisfiesMecke N P (intensity d α))
    (hg : IsHarmonic heat volume s g) (hf : ∀ q, s ≤ q.1 → g q ≠ ∞)
    (ha : 1 < α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hχ : Mask χ) (ht : s ≤ t) (hφ : Measurable φ) (htest : testMass g t φ ≠ ∞)
    (h₂ : SecondSeries (intensity d α) t (maskedSpatialKernel (weight β 0 L) s g χ t φ)) :
    Tendsto (fun b => eLpNorm
      ((fun ω => maskedSpatial α (weight β b L) s g χ t φ (N ω)) - h₂.value hN) 2 P)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply h₂.chaos_tendsto hN (A:=fun b => maskedSpatialKernel (weight β b L) s g χ t φ)
  · filter_upwards [Ioc_mem_nhdsGT hL] with b hb
    exact (band_heatData hg hf ha hβ hb.1 hb.2).spatial_first hχ ht hφ htest
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact retains_spatial (show 0 < b from hb).le
  · intro n p
    filter_upwards [heat_row_eventually β L s g n p] with b hb
    simp only [maskedSpatialKernel,spatialKernel,heatKernel,hb]

end NonlinearEW.Ordered
