import NonlinearEW.OrderedPicardMean
import NonlinearEW.OrderedBridgeCost

/-!
# Averaging the large-mark moment iteration

The finite-band estimate controls the initial term. Independence at
each intermediate time and the two-interval convolution estimate give
a geometric majorant for every Picard iterate.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
variable {A : ℝ≥0∞}
attribute [local irreducible] BK

namespace BridgeBound

theorem iterate (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w)
    (hr : 1 < r) (hr' : r < 2) (hB : B ≠ ∞)
    (hK : A * (2*B) * ENNReal.ofReal (bridgeCost T r) ≤ 1)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1 - s ≤ T) (n : ℕ) :
    (∫⁻ ω, BK heat w s (kprof heat s y) volume c (r-1) A (N ω) n q ∂P) ≤
      2 * B * heat (q.1-s) q.2 y ^ r := by
  induction n generalizing q with
  | zero =>
    simp only [BK,lintegral_zero]
    exact zero_le
  | succ n ih =>
    rw [BK_mean_succ (g:=kprof heat s y) hN measurable_heat hw
      (isHarmonic_heat s y).measurable,show 1+(r-1)=r by ring]
    let f := fun u (v : Fin 2 → ℝ) => heat (q.1-u) q.2 v ^ r * heat (u-s) v y ^ r
    have h₁ : (∫⁻ u in Set.Ioo s q.1, ∫⁻ v,
        (∫⁻ ω, solK heat w c (N ω) (u,v) q ^ r ∂P) *
        (∫⁻ ω, BK heat w s (kprof heat s y) volume c (r-1) A (N ω) n (u,v) ∂P)) ≤
        (B * (2 * B)) * ∫⁻ u in Set.Ioo s q.1, ∫⁻ v, f u v := by
      have hf : B * (2*B) ≠ ∞ := by finiteness
      rw [← lintegral_const_mul' _ _ hf]
      refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' _ _ hf]
      refine lintegral_mono fun v => ?_
      have ha : s < u := hu.1
      have hb : u < q.1 := hu.2
      refine (mul_le_mul' (h u v q hb (by linarith))
        (ih (q:=(u,v)) ha (by dsimp; linarith))).trans (le_of_eq ?_)
      unfold f
      rw [mul_mul_mul_comm]
    have h₂ := h₁.trans (mul_le_mul' le_rfl (bridge_convolution hr hr' hT q.2 y))
    refine (add_le_add (h s y q hq hT) (mul_le_mul' le_rfl h₂)).trans ?_
    calc
      _ = B * heat (q.1-s) q.2 y ^ r +
          (A * (2*B) * ENNReal.ofReal (bridgeCost T r)) * (B * heat (q.1-s) q.2 y ^ r) := by ring
      _ ≤ B * heat (q.1-s) q.2 y ^ r + 1 * (B * heat (q.1-s) q.2 y ^ r) :=
        add_le_add le_rfl (mul_le_mul' hK le_rfl)
      _ = _ := by ring

theorem iterate_sup (h : BridgeBound N P w c T r B)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w)
    (hr : 1 < r) (hr' : r < 2) (hB : B ≠ ∞)
    (hK : A * (2*B) * ENNReal.ofReal (bridgeCost T r) ≤ 1)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1 - s ≤ T) :
    (∫⁻ ω, ⨆ n : ℕ, BK heat w s (kprof heat s y) volume c (r-1) A (N ω) n q ∂P) ≤
      2 * B * heat (q.1-s) q.2 y ^ r := by
  have hm (n : ℕ) : Measurable fun ω =>
      BK heat w s (kprof heat s y) volume c (r-1) A (N ω) n q :=
    BK_measurable_at (g:=kprof heat s y) measurable_heat hw (isHarmonic_heat _ _).measurable
  rw [lintegral_iSup hm (monotone_nat_of_le_succ fun n ω => BK_le_succ _ _ _ _ _ _ _ _ n q)]
  exact iSup_le fun n => h.iterate hN hw hr hr' hB hK y hq hT n

end BridgeBound
end NonlinearEW.Ordered
