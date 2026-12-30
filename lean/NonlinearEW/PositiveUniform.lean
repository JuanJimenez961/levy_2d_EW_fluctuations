import NonlinearEW.PositiveRegion

/-! # Uniform variance constants for the three ordered series -/
open Real Set
noncomputable section
namespace NonlinearEW.Positive

def baseConstant (G b : ℝ) := slopeCap b * U (buffer G b) ^ 2

def pointConstant (G b T : ℝ) := (1 + T * (2 * U (buffer G b))) * baseConstant G b

def bridgeConstant (G b T : ℝ) := (2 * U (buffer G b) + 1) * pointConstant G b T

def spatialConstant (G b T : ℝ) := T * (4*π) * (2*baseConstant G b)

theorem baseConstant_pos (G b : ℝ) : 0 < baseConstant G b :=
  mul_pos (slopeCap_pos _) (pow_pos (U_pos _) _)

theorem pointConstant_pos (G b : ℝ) {T : ℝ} (hT : 0 < T) : 0 < pointConstant G b T := by
  have := baseConstant_pos G b
  have := U_pos (buffer G b)
  unfold pointConstant
  positivity

theorem bridgeConstant_pos (G b : ℝ) {T : ℝ} (hT : 0 < T) : 0 < bridgeConstant G b T := by
  have := pointConstant_pos G b hT
  have := U_pos (buffer G b)
  unfold bridgeConstant
  positivity

theorem spatialConstant_pos (G b : ℝ) {T : ℝ} (hT : 0 < T) : 0 < spatialConstant G b T := by
  have := baseConstant_pos G b
  unfold spatialConstant
  positivity

theorem denominator_half {x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1/2) :
    x / (1-z) ≤ 2*x := by
  rw [div_le_iff₀ (by linarith : 0 < 1-z)]
  nlinarith [mul_le_mul_of_nonneg_left hz hx]

theorem enlargedC_sub {z a : ℝ} (ha : a * C z < 1) :
    enlargedC z a - C z = a * C z * enlargedC z a := by
  have hd := sub_pos.mpr ha
  have h : enlargedC z a * (1-a*C z) = C z := div_mul_cancel₀ _ hd.ne'
  linarith

theorem enlargedU_sub {z a : ℝ} (ha : a * C z < 1) :
    enlargedU z a - U z = a * C z * enlargedU z a := by
  have hd := sub_pos.mpr ha
  have h : enlargedU z a * (1-a*C z) = U z := div_mul_cancel₀ _ hd.ne'
  linarith

namespace Region
variable {κ M τ T G b : ℝ} (h : Region κ M τ T G b)
include h

theorem C_linear : C (zParam κ M τ) ≤ baseConstant G b * κ := by
  refine (C_le_mul_U_sq h.inside).trans ?_
  rw [baseConstant,mul_right_comm]
  exact mul_le_mul h.linear (pow_le_pow_left₀ (U_pos _).le h.U_le _) (sq_nonneg _)
    (mul_nonneg (slopeCap_pos _).le h.lambda.le)

theorem enlargedC_linear :
    enlargedC (zParam κ M τ) (T*τ) ≤ 2*baseConstant G b*κ := by
  rw [mul_assoc]
  exact (denominator_half (C_pos h.inside).le h.half).trans
    (mul_le_mul_of_nonneg_left h.C_linear (by norm_num))

theorem enlargedU_le : enlargedU (zParam κ M τ) (T*τ) ≤ 2 * U (buffer G b) :=
  (denominator_half (U_pos _).le h.half).trans
    (mul_le_mul_of_nonneg_left h.U_le (by norm_num))

theorem enlargedC_le : enlargedC (zParam κ M τ) (T*τ) ≤ 2 * C (buffer G b) :=
  (denominator_half (C_pos h.inside).le h.half).trans
    (mul_le_mul_of_nonneg_left h.C_le (by norm_num))

theorem enlargedU_ge : U (zParam κ M τ) ≤ enlargedU (zParam κ M τ) (T*τ) := by
  apply sub_nonneg.mp
  rw [enlargedU_sub h.denominator]
  exact mul_nonneg (mul_nonneg (mul_nonneg h.horizon.le h.pos.le) (C_pos h.inside).le)
    (enlargedU_nonneg h.denominator)

theorem enlargedU_one : 1 ≤ enlargedU (zParam κ M τ) (T*τ) :=
  (one_lt_U h.inside).le.trans h.enlargedU_ge

theorem enlargement_U :
    enlargedU (zParam κ M τ) (T*τ) - U (zParam κ M τ) ≤
      T * (2 * U (buffer G b)) * baseConstant G b * κ * τ := by
  rw [enlargedU_sub h.denominator]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h.C_linear (mul_nonneg h.horizon.le h.pos.le))
    h.enlargedU_le (enlargedU_nonneg h.denominator)
    (mul_nonneg (mul_nonneg h.horizon.le h.pos.le)
      (mul_nonneg (baseConstant_pos _ _).le h.lambda.le))).trans (le_of_eq ?_)
  ring

theorem enlargement_C :
    enlargedC (zParam κ M τ) (T*τ) - C (zParam κ M τ) ≤
      T * (2 * C (buffer G b)) * baseConstant G b * κ * τ := by
  rw [enlargedC_sub h.denominator]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h.C_linear (mul_nonneg h.horizon.le h.pos.le))
    h.enlargedC_le (enlargedC_nonneg h.inside h.denominator)
    (mul_nonneg (mul_nonneg h.horizon.le h.pos.le)
      (mul_nonneg (baseConstant_pos _ _).le h.lambda.le))).trans (le_of_eq ?_)
  ring

theorem point_variance :
    enlargedU (zParam κ M τ) (T*τ) - 1 ≤ pointConstant G b T * κ := by
  have hu := (U_sub_one_le_C h.inside).trans h.C_linear
  have ht : τ ≤ 1 := h.small.trans (by norm_num)
  have hl := h.enlargement_U.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mul_nonneg h.horizon.le
      (mul_nonneg (by norm_num) (U_pos _).le)) (baseConstant_pos _ _).le) h.lambda.le) ht)
  unfold pointConstant
  linarith

theorem bridge_variance :
    enlargedU (zParam κ M τ) (T*τ) ^ 2 - 1 ≤ bridgeConstant G b T * κ := by
  rw [bridgeConstant,mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul (add_le_add_left h.enlargedU_le 1)
    h.point_variance (sub_nonneg.mpr h.enlargedU_one)
    (by have := U_pos (buffer G b); positivity))
  ring

theorem spatial_variance :
    T * (4*π*τ) * enlargedC (zParam κ M τ) (T*τ) ≤ spatialConstant G b T * κ * τ := by
  have hp := h.pos
  have hT := h.horizon
  refine (mul_le_mul_of_nonneg_left h.enlargedC_linear (by positivity : 0 ≤ T*(4*π*τ))).trans
    (le_of_eq ?_)
  unfold spatialConstant
  ring

end Region
end NonlinearEW.Positive
