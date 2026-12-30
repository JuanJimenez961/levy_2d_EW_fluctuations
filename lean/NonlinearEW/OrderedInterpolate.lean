import NonlinearEW.OrderedProfilePower

/-!
# Interpolation of exponentially small errors

The first moment is used below a deterministic level. The higher
moment bounds the tail. Both contributions have an explicit
exponential rate.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {p r τ ρ a b c d R : ℝ}

def exponentCost (ρ p r : ℝ) := ρ * (r-p) / p

def expError (ρ τ p r : ℝ) := Real.exp (-exponentCost ρ p r / τ)

lemma exponentCost_pos (hρ : 0 < ρ) (hp : 1 < p) (hr : p < r) :
    0 < exponentCost ρ p r :=
  div_pos (mul_pos hρ (sub_pos.mpr hr)) (zero_lt_one.trans hp)

lemma split_power {x : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (hp : 1 < p) (hr : p < r) :
    x^p ≤ R^(p-1)*x + R^(p-r)*x^r := by
  rcases le_total x R with h|h
  · have he : x^p = x^(p-1) * x := by
      simpa only [sub_add_cancel,Real.rpow_one] using
        Real.rpow_add_of_nonneg hx (sub_nonneg.mpr hp.le) zero_le_one
    rw [he]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (sub_nonneg.mpr hp.le)) hx).trans
      (le_add_of_nonneg_right (by positivity))
  · have he : x^p = x^(p-r)*x^r := by rw [← Real.rpow_add (hR.trans_le h),sub_add_cancel]
    rw [he]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hR h (sub_nonpos.mpr hr.le)) (Real.rpow_nonneg hx _)).trans
        (le_add_of_nonneg_left (by positivity))

omit [IsProbabilityMeasure P] in
lemma split_moment (hm : Measurable X)
    (hR : 0 < R) (hp : 1 < p) (hr : p < r) :
    (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal (R^(p-1)) * (∫⁻ ω, ‖X ω‖ₑ ∂P) +
      ENNReal.ofReal (R^(p-r)) * (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) := by
  have h : Measurable (fun ω => ENNReal.ofReal (R^(p-1)) * ‖X ω‖ₑ) :=
    measurable_const.mul hm.eNorm
  rw [← lintegral_const_mul _ hm.eNorm,← lintegral_const_mul _ (hm.eNorm.pow_const r),
    ← lintegral_add_left h]
  refine lintegral_mono fun ω => ?_
  have h₀ := abs_nonneg (X ω)
  have hp' := zero_le_one.trans hp.le
  rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg h₀ hp',
    ENNReal.ofReal_rpow_of_nonneg h₀ (hp'.trans hr.le),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (split_power h₀ hR hp hr)

omit [IsProbabilityMeasure P] in
theorem exp_moment (hm : Measurable X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (ht : 0 < τ) (hp : 1 < p) (hr : p < r) (hr' : r ≤ 2)
    (h₁ : (∫⁻ ω, ‖X ω‖ₑ ∂P) ≤ ENNReal.ofReal (a * Real.exp (-ρ/τ)))
    (h₂ : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal b) :
    (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal ((a+b)*Real.exp (-(ρ*(r-p))/τ)) := by
  refine (split_moment hm (Real.exp_pos (ρ/τ)) hp hr).trans
    ((add_le_add (mul_le_mul' le_rfl h₁) (mul_le_mul' le_rfl h₂)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← Real.exp_mul,← Real.exp_mul,
    mul_left_comm _ a,← Real.exp_add,show ρ/τ * (p-r) = -(ρ*(r-p))/τ by ring,
    mul_comm _ b, add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha) _)
  rw [div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right ht]
  nlinarith

omit [IsProbabilityMeasure P] in
theorem exp_norm (hm : Measurable X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (ht : 0 < τ) (hp : 1 < p) (hr : p < r) (hr' : r ≤ 2)
    (h₁ : (∫⁻ ω, ‖X ω‖ₑ ∂P) ≤ ENNReal.ofReal (a * Real.exp (-ρ/τ)))
    (h₂ : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal b) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((a+b) ^ (1/p) * expError ρ τ p r) := by
  have hp' := zero_lt_one.trans hp
  have h := exp_moment hm ha hb hρ ht hp hr hr' h₁ h₂
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hp'.le]
  refine (ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/p)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.exp_mul,expError,exponentCost]
  ring_nf

end NonlinearEW.Ordered
