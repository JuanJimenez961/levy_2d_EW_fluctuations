import NonlinearEW.BiasCalculus

/-! The Stein test H has positive curvature for small u. Its first derivative is bounded and its third derivative is of order u². -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


def F (u x : ℝ) := Real.arctan (u*x)
def dF (u x : ℝ) := u/(1+(u*x)^2)
def ddF (u x : ℝ) := -(2*u^2)*(u*x)/(1+(u*x)^2)^2

def H (v u x : ℝ) := x*F u x - v*dF u x
def dH (v u x : ℝ) := F u x + x*dF u x - v*ddF u x
def ddH (v u x : ℝ) :=
  2*u/(1+(u*x)^2)^2 + 2*v*u^3*(1-3*(u*x)^2)/(1+(u*x)^2)^3
def dddH (v u x : ℝ) :=
  -(8*u^2)*(u*x)/(1+(u*x)^2)^3 + 24*v*u^4*(u*x)*((u*x)^2-1)/(1+(u*x)^2)^4

lemma first (u x : ℝ) : HasDerivAt (F u) (dF u x) x := by
  simpa [dF,div_eq_mul_inv,mul_comm] using! ((hasDerivAt_id' x).const_mul u).arctan

lemma den_deriv (u x : ℝ) :
    HasDerivAt (fun t => 1+(u*t)^2) (2*(u*x)*u) x := by
  simpa using ((((hasDerivAt_id' x).const_mul u).fun_pow 2).const_add (1:ℝ))

lemma second (u x : ℝ) : HasDerivAt (dF u) (ddF u x) x := by
  convert! (hasDerivAt_const x u).fun_div (den_deriv u x) (by positivity) using 1
  unfold ddF
  ring

lemma third (u x : ℝ) : HasDerivAt (ddF u)
    (-(2*u^3)*(1-3*(u*x)^2)/(1+(u*x)^2)^3) x := by
  convert! (((hasDerivAt_id' x).const_mul u).const_mul (-(2*u^2))).fun_div
    ((den_deriv u x).fun_pow 2) (by positivity) using 1
  norm_num
  field_simp
  ring

lemma H_deriv (v u x : ℝ) : HasDerivAt (H v u) (dH v u x) x := by
  convert! ((hasDerivAt_id' x).mul (first u x)).sub ((second u x).const_mul v) using 1
  rw [one_mul];rfl

lemma dH_deriv (v u x : ℝ) : HasDerivAt (dH v u) (ddH v u x) x := by
  convert! ((first u x).add ((hasDerivAt_id' x).mul (second u x))).sub
    ((third u x).const_mul v) using 1
  unfold ddH dF ddF
  field_simp
  ring

lemma ddH_deriv (v u x : ℝ) : HasDerivAt (ddH v u) (dddH v u x) x := by
  have ha := (hasDerivAt_const x (2*u)).fun_div ((den_deriv u x).fun_pow 2) (by positivity)
  have hb := (((((hasDerivAt_id' x).const_mul u).fun_pow 2).const_mul 3).const_sub
      (1:ℝ)).const_mul (2*v*u^3)
  convert! ha.add (hb.fun_div ((den_deriv u x).fun_pow 3) (by positivity)) using 1
  unfold dddH
  norm_num
  field_simp
  ring

end NonlinearEW.Sharp.Bias
