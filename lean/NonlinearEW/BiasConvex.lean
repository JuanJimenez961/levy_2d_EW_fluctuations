import NonlinearEW.BiasBound

/-! The nonlinear remainder is nonnegative. It dominates a quadratic error on bounded sets. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {u v x R : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hsmall : 6*v*u^2 ≤ 1)

def normalized (v u x : ℝ) := H v u x / lipConst

lemma dH_meas (v u : ℝ) : Measurable (dH v u) :=
  (continuous_iff_continuousAt.mpr (fun x => (dH_deriv v u x).continuousAt)).measurable

include hv hsmall in
lemma unit_lip : LipschitzWith 1 (normalized v u) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,normalized,normalized,
    ← sub_div,abs_div,abs_of_pos lip_pos,div_le_iff₀' lip_pos]
  exact increment (H_deriv v u) (dH_bound hv hsmall) y x

include hv hsmall in
lemma mixed_bound (p q x : ℝ) : |delta (dH v u) p q x| ≤ 12*u^2 * |p| * |q| :=
  mixed (dH_deriv _ _) (ddH_deriv _ _) (dddH_bound hv hsmall) p q x

include hu hv hsmall in
lemma tangent (x z : ℝ) : 0 ≤ H v u (x+z) - H v u x - z*dH v u x := by
  simpa only [zero_div,zero_mul] using quadratic (H_deriv v u) (dH_deriv v u) x z
    (C:=0) (fun s _ => le_trans (by positivity) (ddH_lower hu hv hsmall (x+s*z)))

include hu hv hsmall in
lemma local_tangent (hR : u*(R+R) ≤ 1) {z : ℝ} (hx : |x| ≤ R) (hz : |z| ≤ R) :
    u/8 * z^2 ≤ H v u (x+z) - H v u x - z*dH v u x := by
  rw [show u/8 = u/4/2 by ring]
  refine quadratic (H_deriv v u) (dH_deriv v u) x z ?_
  intro s hs
  have h : |u*(x+s*z)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hu]
    refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add hx ?_)) hu.le) hR
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg z) hs.2).trans hz
  have he : 1+(u*(x+s*z))^2 ≤ 2 := by
    nlinarith [abs_nonneg (u*(x+s*z)),sq_abs (u*(x+s*z))]
  refine le_trans ?_ (ddH_lower hu hv hsmall (x+s*z))
  exact div_le_div_of_nonneg_left hu.le (by positivity) (by nlinarith [sq_nonneg (u*(x+s*z))])

include hu in
lemma F_mono : Monotone (F u) :=
  monotone_of_hasDerivAt_nonneg (first _) (fun x => by change 0 ≤ u/_; positivity)

include hu in
lemma product_pos (x z : ℝ) : 0 ≤ z * (F u (x+z) - F u x) := by
  rcases le_total 0 z with h|h
  · exact mul_nonneg h (sub_nonneg.mpr (F_mono hu (le_add_of_nonneg_right h)))
  exact mul_nonneg_of_nonpos_of_nonpos h
    (sub_nonpos.mpr (F_mono hu (add_le_of_nonpos_right h)))

lemma product_lower (u x z : ℝ) :
    z^2*dF u x - u^2*|z|^3 ≤ z * (F u (x+z)-F u x) := by
  rcases le_total 0 z with h|h
  · have hh := quadratic (first u) (second u) x z (C:=-(2*u^2))
      (fun _ _ => (abs_le.mp (ddF_bound _ _)).1)
    rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_left hh h]
  · have hh := quadratic (f:=fun y => -F u y) (d:=fun y => -dF u y)
      (e:=fun y => -ddF u y) (fun y => (first u y).neg) (fun y => (second u y).neg)
      x z (C:=-(2*u^2)) (fun _ _ => neg_le_neg (abs_le.mp (ddF_bound _ _)).2)
    rw [abs_of_nonpos h]
    nlinarith [mul_le_mul_of_nonpos_left hh h]

end NonlinearEW.Sharp.Bias
