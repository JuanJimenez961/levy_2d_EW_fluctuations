import NonlinearEW.OrderedFubini
import NonlinearEW.OrderedSpatial

/-!
# Interchanging a spatial test and the full compensated series

This identifies the series with the integrated stochastic field, for
every measurable signed test integrable against the heat mean.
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

lemma HeatData.spatial_product_first (h : HeatData α w s g c) (hχ : Mask χ) (t : ℝ)
    (hφ : Measurable φ) (n : ℕ) :
    (∫⁻ u, ‖φ u.1 * maskedKernel w s g χ (t,u.1) n u.2‖ₑ
      ∂volume.prod (simplex (intensity d α) n t)) ≤
      timeMass s c n t * testMass g t φ := by
  have hm : Measurable (fun u : (Fin d → ℝ) × Path (Fin d → ℝ) =>
      ‖φ u.1‖ₑ * heatProduct w s g n (t,u.1) u.2) :=
    (hφ.comp measurable_fst).eNorm.mul ((measurable_heatProduct h.meas h.harmonic.measurable s n).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hi (u : (Fin d → ℝ) × Path (Fin d → ℝ)) :
      ‖φ u.1 * maskedKernel w s g χ (t,u.1) n u.2‖ₑ ≤ ‖φ u.1‖ₑ * heatProduct w s g n (t,u.1) u.2 := by
    rw [eNorm_mul,maskedKernel,eNorm_mul]
    exact mul_le_mul' le_rfl
      ((mul_le_mul' (hχ.enorm n _) (heatKernel_le _ _ _ _ _ _)).trans_eq (one_mul _))
  refine (lintegral_mono hi).trans_eq ?_
  rw [lintegral_prod _ hm.aemeasurable,testMass,
    ← lintegral_const_mul' _ _ (timeMass_finite _ _ _ _)]
  apply lintegral_congr
  intro x
  dsimp only
  rw [lintegral_const_mul' _ _ (by finiteness),heat_mass h.meas h.harmonic h.mass n (t,x)]
  exact mul_left_comm _ _ _

theorem HeatData.maskedSpatial_fubini (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α)) (hχ : Mask χ)
    (ht : s ≤ t) (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞) :
    (fun ω => maskedSpatial α w s g χ t φ (N ω)) =ᵐ[P]
      fun ω => ∫ x, φ x * masked α w s g χ (t,x) (N ω) := by
  let L := fun n x p => φ x * maskedKernel w s g χ (t,x) n p
  have hm (n) : Measurable (uncurry (L n)) :=
    (hφ.comp measurable_fst).mul ((measurable_maskedKernel h.meas h.harmonic.measurable s hχ n).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hs : (∑' n, 2^n * ∫⁻ u, ‖L n u.1 u.2‖ₑ ∂volume.prod (simplex (intensity d α) n t)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (factorial_summable (2*c*(t-s)) hf) (tsum_le_tsum fun n => ?_)
    rw [← timeMass_eq (mul_nonneg (by norm_num) h.nonneg) ht n,← timeMass_mul,mul_assoc]
    exact mul_le_mul' le_rfl (h.spatial_product_first hχ t hφ n)
  have he := chaos_fubini hN hm hs
  have he₁ : maskedSpatialKernel w s g χ t φ = fun n p => ∫ x, L n x p := by
    funext n p
    exact maskedSpatialKernel_eq _ _ _ _ _ _ _ _
  rw [maskedSpatial,he₁]
  filter_upwards [he] with ω hω
  rw [hω]
  apply integral_congr_ae
  filter_upwards with x
  simp only [chaos,L,I_const_mul,tsum_mul_left,masked]

/-- Also valid for the globally unmasked chaos. -/
theorem HeatData.spatial_expansion (h : HeatData α w s g c)
    (hN : SatisfiesMecke N P (intensity d α))
    (ht : s ≤ t) (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞) :
    (fun ω => chaos (intensity d α) t (fun n => spatialKernel w s g n t φ) (N ω)) =ᵐ[P]
      fun ω => ∫ x, φ x * (sol heat w s g c (N ω) (t,x)).toReal := by
  have hχ : Mask (fun (_ : ℕ) (_ : Path (Fin d → ℝ)) => 1) :=
    ⟨fun _ => measurable_const,fun _ _ => by simp⟩
  have he := h.maskedSpatial_fubini hN hχ ht hφ hf
  unfold maskedSpatial masked maskedSpatialKernel maskedKernel at he
  simp only [one_mul] at he
  let L := fun x ω => chaos (intensity d α) t (fun n => heatKernel w s g n (t,x)) (N ω)
  let R := fun x ω => (sol heat w s g c (N ω) (t,x)).toReal
  have hL : Measurable (uncurry L) := by
    apply measurable_chaos_param (μ:=intensity d α)
      (f:=fun u => fun n => heatKernel w s g n (t,u.1)) measurable_const _
      (N.measurable.comp measurable_snd)
    exact fun n => (measurable_heatKernel h.meas h.harmonic.measurable s n).comp
      ((measurable_const.prodMk measurable_fst.fst).prodMk measurable_snd)
  have hR : Measurable (uncurry R) :=
    ((measurable_sol_kernel heat w s g measurable_heat h.meas h.harmonic.measurable c N).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).ennreal_toReal
  have ha : ∀ᵐ ω ∂P, ∀ᵐ x, L x ω = R x ω := by
    refine (Measure.ae_ae_comm (p:=fun x ω => L x ω = R x ω)
      (measurableSet_eq_fun hL hR)).mp ?_
    filter_upwards with x
    filter_upwards [expansion_ae hN h.meas h.harmonic h.nonneg h.mass h.finite (t,x) ht] with ω hω
    exact hω.tsum_eq
  filter_upwards [he,ha] with ω hw hω
  refine hw.trans (integral_congr_ae ?_)
  filter_upwards [hω] with x hx
  exact congrArg (φ x * ·) hx

end NonlinearEW.Ordered
