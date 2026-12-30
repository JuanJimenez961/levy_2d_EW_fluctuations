import NonlinearEW.PositiveUniform

/-! # First-order accuracy of the variance bounds at a fixed size cap -/
open Real Set
noncomputable section
namespace NonlinearEW.Positive

theorem slope_upper {R x y B : ℝ} (hx : 0 < x) (hy : y ≤ R) (hxy : x ≤ y)
    {f f' : ℝ → ℝ} (hd : ∀ z ∈ Ioc 0 R, HasDerivAt f (f' z) z)
    (hu : ∀ z ∈ Ioc 0 R, f' z ≤ B) :
    f y - f x ≤ B * (y-x) := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  have hs : Icc x y ⊆ Ioc 0 R := fun z hz => ⟨hx.trans_le hz.1,hz.2.trans hy⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun z hz => (hd z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hs (Ioo_subset_Icc_self hz)))
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← he]
  exact hu z (hs (Ioo_subset_Icc_self hz))

theorem slope_A {R z : ℝ} (hR : R ∈ Ioo 0 radius) (hz : z ∈ Ioc 0 R) :
    C z / z ≤ U R ^ 2 := by
  have h : z ∈ Ioo 0 radius := ⟨hz.1,hz.2.trans_lt hR.2⟩
  rw [div_le_iff₀ hz.1,mul_comm]
  exact (C_le_mul_U_sq h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (U_pos _).le (strictMonoOn_U.monotoneOn h hR hz.2) _) hz.1.le)

theorem bound_U_sub {R x y : ℝ} (hR : R ∈ Ioo 0 radius)
    (hx : 0 < x) (hy : y ≤ R) (hxy : x ≤ y) :
    U y - U x ≤ U R ^ 3 * (y-x) := by
  have hs : Ioc 0 R ⊆ Ioo 0 radius := Ioc_subset_Ioo_right hR.2
  apply slope_upper hx hy hxy (fun z hz => hasDerivAt_U (hs hz))
  intro z hz
  rw [show U R ^ 3 = U R * U R ^ 2 by ring]
  exact mul_le_mul (strictMonoOn_U.monotoneOn (hs hz) hR hz.2) (slope_A hR hz)
    (div_nonneg (C_pos (hs hz)).le hz.1.le) (U_pos _).le

theorem bound_C_sub {R x y : ℝ} (hR : R ∈ Ioo 0 radius)
    (hx : 0 < x) (hy : y ≤ R) (hxy : x ≤ y) :
    C y - C x ≤ (C R + U R) * U R ^ 2 * (y-x) := by
  have hs : Ioc 0 R ⊆ Ioo 0 radius := Ioc_subset_Ioo_right hR.2
  apply slope_upper hx hy hxy (fun z hz => hasDerivAt_C (hs hz))
  intro z hz
  rw [show (C z ^ 2 + C z * U z) / z = (C z + U z) * (C z / z) by ring]
  exact mul_le_mul (add_le_add (strictMonoOn_C.monotoneOn (hs hz) hR hz.2)
    (strictMonoOn_U.monotoneOn (hs hz) hR hz.2)) (slope_A hR hz)
    (div_nonneg (C_pos (hs hz)).le hz.1.le) (add_nonneg (C_pos hR).le (U_pos _).le)

def pointCorrection (G b T M : ℝ) :=
  T * (2 * U (buffer G b)) * baseConstant G b + U (buffer G b) ^ 3 * slopeCap b * log M

def bridgeCorrection (G b T M : ℝ) :=
  3 * U (buffer G b) * pointCorrection G b T M

def freeCorrection (G b T M : ℝ) :=
  T * (2 * C (buffer G b)) * baseConstant G b +
    (C (buffer G b) + U (buffer G b)) * U (buffer G b)^2 * slopeCap b * log M

namespace Region
variable {κ M τ T G b : ℝ} (h : Region κ M τ T G b)
include h

theorem point_fixed :
    enlargedU (zParam κ M τ) (T*τ) ≤ U (κ/(4*π)) + pointCorrection G b T M * κ * τ := by
  have he := (bound_U_sub h.inner h.base_inside.1 h.below.le h.base_le).trans
    (mul_le_mul_of_nonneg_left h.z_shift (pow_nonneg (U_pos _).le _))
  unfold pointCorrection
  linarith [h.enlargement_U]

theorem bridge_fixed :
    enlargedU (zParam κ M τ) (T*τ) ^ 2 ≤ U (κ/(4*π)) ^ 2 + bridgeCorrection G b T M * κ * τ := by
  have hu := strictMonoOn_U.monotoneOn h.base_inside h.inside h.base_le
  have h₁ : enlargedU (zParam κ M τ) (T*τ) + U (κ/(4*π)) ≤ 3 * U (buffer G b) := by
    linarith [h.enlargedU_le,h.U_le]
  have h₂ : enlargedU (zParam κ M τ) (T*τ) - U (κ/(4*π)) ≤ pointCorrection G b T M * κ * τ :=
    sub_le_iff_le_add'.mpr h.point_fixed
  have he := mul_le_mul h₁ h₂ (sub_nonneg.mpr (hu.trans h.enlargedU_ge))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (U_pos _).le)
  unfold bridgeCorrection
  linarith

theorem free_fixed :
    enlargedC (zParam κ M τ) (T*τ) ≤ C (κ/(4*π)) + freeCorrection G b T M * κ * τ := by
  have he := (bound_C_sub h.inner h.base_inside.1 h.below.le h.base_le).trans
    (mul_le_mul_of_nonneg_left h.z_shift (mul_nonneg
      (add_nonneg (C_pos h.inner).le (U_pos _).le) (sq_nonneg _)))
  unfold freeCorrection
  linarith [h.enlargement_C]

theorem free_normalized :
    4*π / κ * enlargedC (zParam κ M τ) (T*τ) ≤
      sigma κ ^ 2 + (4*π*freeCorrection G b T M) * τ := by
  have hc : κ ∈ Ioo 0 critical := by
    refine ⟨h.lambda,?_⟩
    have he := (div_lt_iff₀ (by positivity : 0 < 4*π)).mp h.base_inside.2
    rwa [critical,mul_comm]
  rw [sigma_formula hc,mul_assoc (4*π / κ)]
  have he := mul_le_mul_of_nonneg_left h.free_fixed
    (div_nonneg (by positivity : 0 ≤ 4*π) h.lambda.le)
  refine he.trans (le_of_eq ?_)
  have := h.lambda
  unfold C
  field_simp

end Region
end NonlinearEW.Positive
