import NonlinearEW.ExpansionEnergy

/-! Both sections of the kernel and the exact second moment. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

def sideCost (M : ℝ) := (1+D.bound)^3 * M^2

lemma sideCost_nn (M : ℝ) : 0 ≤ sideCost D M := by
  unfold sideCost
  positivity [bound_nn D]

include hα h₂ hβ ha hb hM hlim hmax in
lemma kept_section {z : Z} {F G : Z → ℝ}
    (hg : Side D α β a b z G)
    (hf : ∀ y, ‖F y‖ₑ^2 ≤ ENNReal.ofReal (1+D.bound) * ‖G y‖ₑ ^ mid α) :
    (∫⁻ y, ‖F y‖ₑ^2 ∂intensity 2 α) ≤
      ENNReal.ofReal (sideCost D M * cost α β (mid α) D.t) := by
  have ht := mid_left h₂
  have ht' := mid_right h₂
  have hp := (zero_lt_one.trans (hα.trans ht)).le
  have hc := cost_nn hα hβ.le ht ht' D.ht.le
  have hm := mark_nn hα h₂ ha.le b z.2.2
  have hu := mark_le hα h₂ (zero_le_one.trans hM) hlim a z.2.2
  have hv : mark α a b z.2.2 ^ mid α ≤ M^2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow hm hu hp).trans
      (Real.rpow_le_rpow_of_exponent_le hM ht'.le)
  have he := hg.budget hα h₂ hβ.le ha hb hmax ht ht'
  have he' := (le_mul_of_one_le_left' (show (1:ℝ≥0∞) ≤ 4 by norm_num)).trans he
  refine (lintegral_mono hf).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl he').trans ?_
  have hd := bound_nn D
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (1+D.bound)^2 * cost α β (mid α) D.t))
    (by positivity : 0 ≤ 1+D.bound)).trans_eq (by unfold sideCost; ring)

include hα h₂ hβ ha hb hM hlim hδ hd hmax in
lemma kept_sides (z : Z) :
    (∫⁻ y, ‖kept D α β a b δ z y‖ₑ^2 ∂intensity 2 α) ≤
      ENNReal.ofReal (sideCost D M * cost α β (mid α) D.t) ∧
    (∫⁻ y, ‖kept D α β a b δ y z‖ₑ^2 ∂intensity 2 α) ≤
      ENNReal.ofReal (sideCost D M * cost α β (mid α) D.t) := by
  have h := kept_square D hα h₂ hβ hδ hd ha.le b
  exact ⟨kept_section D hα h₂ hβ ha hb hM hlim hmax
      (row_side D hα h₂ ha.le β b z) (h z),
    kept_section D hα h₂ hβ ha hb hM hlim hmax
      (F:=fun y => kept D α β a b δ y z) (col_side D hα h₂ hβ ha.le b z) (fun y => h y z)⟩

include hN in
theorem double_square {L : Z → Z → ℝ} (hL : Pair α L)
    (h₂ : (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ^2 ∂intensity 2 α ∂intensity 2 α) ≠ ∞) :
    (∫⁻ ω, ‖double α L (N ω)‖ₑ^2 ∂P) =
      ∫⁻ z, ∫⁻ y, ‖L z y‖ₑ^2 ∂intensity 2 α ∂intensity 2 α := by
  have hi := hL.first hN
  have he := Positive.Moment.double_isometry hN hL (Positive.Moment.double_rows hL h₂)
  have hd : Ordered.PredictableDomain N P (intensity 2 α) (innerJump α L) :=
    ⟨hi.meas,hi.pred,hi.finite,he.trans_ne h₂⟩
  exact (Ordered.PredictableDomain.one_step hN hd).2.1.trans he

end NonlinearEW.Sharp.Expansion
