import NonlinearEW.BiasDerivative

/-! Global derivative bounds and a lower bound for the curvature. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {u v x R : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hsmall : 6*v*u^2 ≤ 1)

lemma abs_denom (y : ℝ) : |y| ≤ 1+y^2 := by
  nlinarith [sq_abs y,sq_nonneg (|y|-1)]

lemma F_bound (u x : ℝ) : |F u x| ≤ Real.pi/2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩

lemma F_meas (u : ℝ) : Measurable (F u) :=
  (continuous_iff_continuousAt.mpr (fun x => (first u x).continuousAt)).measurable

lemma dF_meas (u : ℝ) : Measurable (dF u) :=
  (continuous_iff_continuousAt.mpr (fun x => (second u x).continuousAt)).measurable

include hu in
lemma dF_bound (x : ℝ) : |dF u x| ≤ u := by
  rw [dF,abs_of_nonneg (by positivity)]
  exact div_le_self hu.le (le_add_of_nonneg_right (sq_nonneg _))

include hu in
lemma dF_lower (x : ℝ) : u*(1-u^2*x^2) ≤ dF u x := by
  rw [dF,le_div_iff₀ (by positivity),mul_pow]
  nlinarith [mul_nonneg hu.le (sq_nonneg (u^2*x^2))]

lemma ddF_bound (u x : ℝ) : |ddF u x| ≤ 2*u^2 := by
  rw [ddF,abs_div,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*u^2),
    abs_of_nonneg (by positivity : 0 ≤ (1+(u*x)^2)^2),div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_denom _).trans
    (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide))) (by positivity)

def lipConst := Real.pi/2+2
lemma lip_pos : 0 < lipConst := by unfold lipConst; positivity

include hv hsmall in
lemma dH_bound (x : ℝ) : |dH v u x| ≤ lipConst := by
  have h₁ : |x*dF u x| ≤ 1 := by
    rw [dF,← mul_div_assoc,mul_comm x u,abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 1+(u*x)^2)]
    exact (div_le_one (by positivity)).mpr (abs_denom _)
  have h₂ : |v*ddF u x| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left (ddF_bound _ _) hv).trans
      (by linarith [mul_nonneg hv (sq_nonneg u)])
  refine (abs_sub _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  unfold lipConst
  linarith [F_bound u x]

include hu hv hsmall in
lemma ddH_lower (x : ℝ) : u/(1+(u*x)^2)^2 ≤ ddH v u x := by
  unfold ddH
  field_simp
  have h : 0 ≤ 1 - 6*v*u^2 := by linarith
  nlinarith [mul_nonneg h (sq_nonneg (u*x)),mul_nonneg hv (sq_nonneg u)]

lemma ratio_one (y : ℝ) : |y| ≤ (1+y^2)^3 :=
  (abs_denom _).trans (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide))

lemma ratio_two (y : ℝ) : |y| * |y^2-1| ≤ (1+y^2)^4 := by
  have h : |y^2-1| ≤ 1+y^2 := abs_le.mpr ⟨by nlinarith,by linarith⟩
  exact (mul_le_mul (ratio_one _) h (abs_nonneg _) (by positivity)).trans_eq (by ring)

include hv hsmall in
lemma dddH_bound (x : ℝ) : |dddH v u x| ≤ 12*u^2 := by
  unfold dddH
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_neg,abs_mul (24*v*u^4*(u*x)),abs_mul (24*v*u^4),
    abs_of_nonneg (by positivity : 0 ≤ 8*u^2),
    abs_of_nonneg (by positivity : 0 ≤ 24*v*u^4),
    abs_of_nonneg (by positivity : 0 ≤ (1+(u*x)^2)^3),
    abs_of_nonneg (by positivity : 0 ≤ (1+(u*x)^2)^4)]
  refine le_trans (b:=8*u^2+24*v*u^4) (add_le_add ?_ ?_) ?_
  · exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (ratio_one _) (by positivity))
  · rw [mul_assoc (24*v*u^4)]
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (ratio_two _) (by positivity))
  · nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg u)]

end NonlinearEW.Sharp.Bias
