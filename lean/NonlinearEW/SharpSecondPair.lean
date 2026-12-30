import NonlinearEW.SharpSecondTangent

/-!
# Ordered two-point kernels on the absolute first-moment domain
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

structure Pair (α : ℝ) (L : Z → Z → ℝ) : Prop where
  meas : Measurable (uncurry L)
  before : ∀ z y, z.1 ≤ y.1 → L z y = 0
  integ : Integrable (uncurry L) ((intensity 2 α).prod (intensity 2 α))

variable {L : Z → Z → ℝ}

lemma inner_pred (α : ℝ) (h : ∀ z y, z.1 ≤ y.1 → L z y = 0) :
    IsPredictableFun (innerJump α L) := by
  intro z y n hz
  obtain ⟨d,hd,he⟩ := finitize_add_dirac (intensity 2 α) n y
  unfold innerJump
  rw [he]
  rcases hd with rfl|rfl
  · rw [add_zero]
  simp only [single,compInt]
  by_cases hi : Integrable (L z) (finitize (intensity 2 α) n)
  · rw [integral_add_measure hi (integrable_dirac (a:=y) (by simp)),integral_dirac,h _ _ hz,add_zero]
  · rw [integral_undef (mt Integrable.left_of_add_measure hi),integral_undef hi]

namespace Pair
lemma row (hL : Pair α L) (z : Z) : Measurable (L z) :=
  hL.meas.comp (measurable_const.prodMk measurable_id)

lemma col (hL : Pair α L) (y : Z) : Measurable (fun z => L z y) :=
  hL.meas.comp (measurable_id.prodMk measurable_const)

lemma first (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α)) :
    First N P α (innerJump α L) := by
  refine ⟨inner_meas α hL.meas,inner_pred α hL.before,?_⟩
  have hm : Measurable (uncurry (fun z ω => ‖innerJump α L z (N ω)‖ₑ)) :=
    (measurable_comp_kernel (inner_meas α hL.meas)).eNorm
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  have hi := hL.integ.hasFiniteIntegral
  change (∫⁻ u, ‖uncurry L u‖ₑ ∂(intensity 2 α).prod (intensity 2 α)) < ∞ at hi
  rw [lintegral_prod _ hL.meas.eNorm.aemeasurable] at hi
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a:=2) ENNReal.ofNat_ne_top hi.ne) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono
  intro z
  have he : (∫⁻ ω, ‖innerJump α L z (N ω)‖ₑ ∂P) =
      ∫⁻ ω, ‖single α (L z) (N ω)‖ₑ ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_finitize_eq hN] with ω hω
    rw [innerJump,hω]
  dsimp only
  rw [he]
  have h := lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    (G:=fun y _ => L z y) ((hL.row z).comp measurable_fst) (by simp) (fun _ _ _ _ => rfl)
  rw [lintegral_const,measure_univ,mul_one] at h
  exact h

/-- Pairing the ordered integral against a bounded function of a deterministic
compensated integral. This does not require a square-integrable kernel. -/
theorem dual (hL : Pair α L) (hN : SatisfiesMecke N P (intensity 2 α))
    {f : Z → ℝ} (hm : Measurable f) (hi : Integrable f (intensity 2 α))
    {F : ℝ → ℝ} (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω, double α L (N ω) * F (single α f (N ω)) ∂P) =
      ∫ z, ∫ y, L z y * ∫ ω, delta F (f z) (f y) (single α f (N ω)) ∂P
        ∂intensity 2 α ∂intensity 2 α := by
  refine ((hL.first hN).dual hN hm hi hF hB).trans (integral_congr_ae ?_)
  filter_upwards [hL.integ.prod_right_ae] with z hz
  let H := fun x => F (x+f z) - F x
  have hmeas : Measurable H := (hF.comp (measurable_id.add_const _)).sub hF
  have h := single_dual hN (hL.row z) hz hm hi hmeas (delta_bound hB _)
  have he : (fun ω => innerJump α L z (N ω)) =ᵐ[P] fun ω => single α (L z) (N ω) := by
    filter_upwards [ae_finitize_eq hN] with ω hω
    rw [innerJump,hω]
  have hh := integral_congr_ae (he.mono (fun ω h => congrArg (· * H (single α f (N ω))) h))
  simp only [H] at h hh
  simp only [delta]
  exact hh.trans h
end Pair

end NonlinearEW.Sharp
