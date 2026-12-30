import NonlinearEW.PositiveBoundedField

/-! # Mixed fourth moments of two scalar compensated integrals -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

attribute [local irreducible] before current

theorem square_integral_mul {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {f g : A → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂ν)^2 ≤ (∫⁻ x, f x ^ 2 ∂ν) * ∫⁻ x, g x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_two] at h
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast]
  norm_num

theorem square_drift (α : ℝ) (hf : Measurable (uncurry F)) (hg : Measurable (uncurry G))
    (m : Env d) :
    ‖∫ z, F z m * G z m ∂intensity d α‖ₑ ^ 2 ≤ size α F m * size α G m := by
  have h := eNorm_integral_le_lintegral_eNorm (μ := intensity d α) (fun z => F z m * G z m)
  simp_rw [eNorm_mul] at h
  exact (pow_le_pow_left' h _).trans (square_integral_mul
    (hf.comp (measurable_id.prodMk measurable_const)).eNorm
    (hg.comp (measurable_id.prodMk measurable_const)).eNorm)

theorem square_four (w x y z : ℝ) :
    ‖w+x+y+z‖ₑ ^ 2 ≤ 4 * (‖w‖ₑ ^ 2 + ‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2 + ‖z‖ₑ ^ 2) := by
  have h : (w+x+y+z)^2 ≤ 4*(w^2+x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (w-x),sq_nonneg (w-y),sq_nonneg (w-z),sq_nonneg (x-y),
      sq_nonneg (x-z),sq_nonneg (y-z)]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
  simpa only [real_sq,ENNReal.ofReal_ofNat] using he

theorem mixed (hN : SatisfiesMecke N P (intensity d α))
    {S : Set (Jump d)} {B C : ℝ}
    (hf : BoundedField α S B F) (hg : BoundedField α S C G) :
    (∫⁻ ω, ‖compInt F (intensity d α) (N ω)‖ₑ ^ 2 *
        ‖compInt G (intensity d α) (N ω)‖ₑ ^ 2 ∂P) ≤
    4 * ((∫⁻ ω, ‖compInt G (intensity d α) (N ω)‖ₑ ^ 2 * size α F (N ω) ∂P) +
         (∫⁻ ω, ‖compInt F (intensity d α) (N ω)‖ₑ ^ 2 * size α G (N ω) ∂P) +
         (∫⁻ ω, ∫⁻ z, ‖F z (N ω)‖ₑ ^ 2 * ‖G z (N ω)‖ₑ ^ 2 ∂intensity d α ∂P) +
         (∫⁻ ω, size α F (N ω) * size α G (N ω) ∂P)) := by
  have h₁ := hf.cross_domain hN hg
  have h₂ := hg.cross_domain hN hf
  have h₃ := (hf.diag hg).domain (N := N) (P := P)
  let I (J : Input d) (ω : Ω) := compInt J (intensity d α) (N ω)
  let D (ω : Ω) := ∫ z, F z (N ω) * G z (N ω) ∂intensity d α
  have hI {J : Input d} (hJ : PredictableDomain N P (intensity d α) J) :
      Measurable fun ω => ‖I J ω‖ₑ ^ 2 := (measurable_compInt_kernel N hJ.meas).eNorm.pow_const _
  calc
    _ ≤ ∫⁻ ω, 4 * (‖I (cross α F G) ω‖ₑ ^ 2 + ‖I (cross α G F) ω‖ₑ ^ 2 +
          ‖I (diagonal F G) ω‖ₑ ^ 2 + ‖D ω‖ₑ ^ 2) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [product_formula hN hf.domain hg.domain h₂ h₃] with ω hw
      rw [← mul_pow,← eNorm_mul,hw]
      exact square_four _ _ _ _
    _ ≤ _ := by
      have hm : Measurable fun ω => ‖I (cross α F G) ω‖ₑ ^ 2 + ‖I (cross α G F) ω‖ₑ ^ 2 :=
        (hI h₁).add (hI h₂)
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,lintegral_add_left
        (show Measurable fun ω => ‖I (cross α F G) ω‖ₑ ^ 2 + ‖I (cross α G F) ω‖ₑ ^ 2 +
          ‖I (diagonal F G) ω‖ₑ ^ 2 from hm.add (hI h₃)),lintegral_add_left hm,
        lintegral_add_left (hI h₁)]
      unfold I
      rw [(h₁.one_step hN).2.1,(h₂.one_step hN).2.1,(h₃.one_step hN).2.1]
      simp only [diagonal,eNorm_mul,mul_pow]
      exact mul_le_mul' le_rfl (add_le_add (add_le_add
        (add_le_add (hf.cross_bound hN hg) (hg.cross_bound hN hf)) le_rfl)
        (lintegral_mono fun ω => square_drift α hf.meas hg.meas (N ω)))

end NonlinearEW.Positive.Moment
