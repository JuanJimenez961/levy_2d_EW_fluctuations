import NonlinearEW.PositiveRowProduct

/-!
# The two logarithmic changes of variables

The same substitution `x ↦ M exp(-x/τ)` computes the squared size
measure and the logarithmic length measure. Both identities are for
arbitrary nonnegative test functions.
-/
open MeasureTheory Set Real Filter Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def fromLog (τ M y : ℝ) := M * exp (-(y/τ))

theorem fromLog_pos {M : ℝ} (hM : 0 < M) (τ y : ℝ) : 0 < fromLog τ M y :=
  mul_pos hM (exp_pos _)

theorem fromLog_vertical {τ M v : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hv : 0 < v) :
    fromLog τ M (vertical τ M v) = v := by
  rw [fromLog,vertical,mul_div_cancel_left₀ _ hτ.ne',exp_neg,exp_log (div_pos hM hv),inv_div,
    mul_div_cancel₀ _ hM.ne']

theorem vertical_fromLog {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M) (y : ℝ) :
    vertical τ M (fromLog τ M y) = y := by
  rw [vertical,fromLog,exp_neg,← div_eq_mul_inv,div_div_cancel₀ hM.ne',log_exp,
    mul_div_cancel₀ _ hτ.ne']

theorem height_fromLog {τ M y : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hy : 0 ≤ y) :
    height τ (fromLog τ M y) M = y := by
  rw [height,fromLog,exp_neg,← div_eq_mul_inv,div_div_cancel₀ hM.ne',log_exp,
    max_eq_right (div_nonneg hy hτ.le),mul_div_cancel₀ _ hτ.ne']

theorem fromLog_image {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M) :
    fromLog τ M '' Ici 0 = Ioc 0 M := by
  ext v
  constructor
  · rintro ⟨y,(hy : 0 ≤ y),rfl⟩
    exact ⟨fromLog_pos hM _ _,mul_le_of_le_one_right hM.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hy hτ.le)))⟩
  · intro hv
    exact ⟨vertical τ M v,mul_nonneg hτ.le
      (Real.log_nonneg ((one_le_div hv.1).mpr hv.2)),fromLog_vertical hτ hM hv.1⟩

theorem fromLog_deriv (τ M y : ℝ) :
    HasDerivAt (fromLog τ M) (-(fromLog τ M y / τ)) y := by
  have h := (((hasDerivAt_id' y).div_const τ).neg.exp).const_mul M
  convert h using 1
  · rfl
  · simp only [fromLog,Pi.neg_apply]
    ring

theorem logarithmic_substitution {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M) (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioc 0 M, f v) =
      ∫⁻ y in Ici 0, ENNReal.ofReal (fromLog τ M y / τ) * f (fromLog τ M y) := by
  have hi : Injective (fromLog τ M) := LeftInverse.injective (vertical_fromLog hτ hM)
  rw [← fromLog_image hτ hM, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun y _ => (fromLog_deriv τ M y).hasDerivWithinAt) hi.injOn]
  simp only [abs_neg, fun y => abs_of_pos (div_pos (fromLog_pos hM τ y) hτ)]

theorem logarithmic_gap {τ E : ℝ} (hτ : 0 < τ) (hE : 0 < E) (F : ℝ → ℝ≥0∞) :
    (∫⁻ d in Ioc 0 E, ENNReal.ofReal d⁻¹ * F (height τ d E)) =
      ENNReal.ofReal τ⁻¹ * ∫⁻ x in Ici 0, F x := by
  rw [logarithmic_substitution hτ hE,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  have hv := fromLog_pos hE τ x
  rw [height_fromLog hτ hE hx,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hv.ne',one_mul]

theorem fromLog_rpow {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M) (y : ℝ) :
    (fromLog τ M y) ^ τ = M ^ τ * exp (-y) := by
  rw [fromLog,Real.mul_rpow hM.le (exp_pos _).le,← Real.exp_mul,neg_mul,
    div_mul_cancel₀ _ hτ.ne']

theorem size_jacobian {α κ M : ℝ} (ha : α < 2) (hM : 0 < M) (y : ℝ) :
    (fromLog (2-α) M y / (2-α)) *
      (κ * (2-α)^2 * fromLog (2-α) M y ^ (-α) * fromLog (2-α) M y) =
      κ * (2-α) * M ^ (2-α) * exp (-y) := by
  have hτ := sub_pos.mpr ha
  have hv := fromLog_pos hM (2-α) y
  have hp : fromLog (2-α) M y ^ (2-α) =
      (fromLog (2-α) M y)^2 * fromLog (2-α) M y ^ (-α) := by
    rw [← Real.rpow_two,← Real.rpow_add hv,← sub_eq_add_neg]
  rw [mul_assoc (κ*(2-α)),← fromLog_rpow hτ hM, hp]
  field_simp

theorem logarithmic_size {α κ M : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ENNReal.ofReal v * F (vertical (2-α) M v) ∂sizes α (κ*(2-α)^2) M) =
      ENNReal.ofReal (κ * (2-α) * M ^ (2-α)) * ∫⁻ y, F y ∂marks := by
  have hτ := sub_pos.mpr ha
  rw [sizes_integral (by unfold vertical; fun_prop),logarithmic_substitution hτ hM,marks,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have hv := fromLog_pos hM (2-α) y
  rw [vertical_fromLog hτ hM,Pi.mul_apply,← mul_assoc _ _ (F y),← mul_assoc _ _ (F y),
    ← mul_assoc _ _ (F y),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    size_jacobian ha hM]

end NonlinearEW.Positive
