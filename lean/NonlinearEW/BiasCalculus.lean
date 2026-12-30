import NonlinearEW.SharpSecondTangentBound

/-! Taylor inequalities for a bounded perturbation of a linear-growth test. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {f d e : ℝ → ℝ} {C : ℝ}

lemma increment (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, |d x| ≤ C)
    (x y : ℝ) : |f y - f x| ≤ C * |y-x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=d) (fun t _ => (hd t).hasDerivWithinAt) (C:=C)
    (fun t _ => by rw [Real.norm_eq_abs]; exact he t)
      convex_univ (mem_univ x) (mem_univ y)

lemma mixed (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x)
    (hc : ∀ x, |e x| ≤ C) (u v x : ℝ) : |delta f u v x| ≤ C * |u| * |v| := by
  have h (z : ℝ) : HasDerivAt (fun t => f (t+u)-f t) (d (z+u)-d z) z :=
    (HasDerivAt.comp_add_const z u (hd (z+u))).sub (hd z)
  have h' (z : ℝ) : |d (z+u)-d z| ≤ C * |u| := by
    simpa only [add_sub_cancel_left] using increment he hc z (z+u)
  simpa only [delta,add_sub_cancel_left] using increment h h' x (x+v)

lemma derivative_nonneg (hd : ∀ x, HasDerivAt f (d x) x)
    (he : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ d x) :
    MonotoneOn f (Icc (0:ℝ) 1) := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => he x (interior_subset hx))

lemma quadratic (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x)
    (x z : ℝ) (hc : ∀ s ∈ Icc (0:ℝ) 1, C ≤ e (x + s*z)) :
    C/2 * z^2 ≤ f (x+z)-f x-z*d x := by
  have hx (s : ℝ) : HasDerivAt (fun s => x + s*z) z s := by
    simpa using (((hasDerivAt_id' s).mul_const z).const_add x)
  let F := fun s => f (x+s*z)-s*(z*d x)-C/2*z^2*s^2
  let D := fun s => d (x+s*z)*z-z*d x-C*z^2*s
  have h₁ (s : ℝ) : HasDerivAt F (D s) s := by
    convert! (((hd _).comp s (hx s)).sub ((hasDerivAt_id' s).mul_const
      (z*d x))).sub (((hasDerivAt_id' s).pow 2).const_mul (C/2*z^2)) using 1
    simp [D];ring
  have h₂ (s : ℝ) : HasDerivAt D ((e (x+s*z)-C)*z^2) s := by
    convert! ((((he _).comp s (hx s)).mul_const z).sub_const (z*d x)).sub
      ((hasDerivAt_id' s).const_mul (C*z^2)) using 1
    ring
  have h₃ := derivative_nonneg h₂ (fun s hs =>
    mul_nonneg (sub_nonneg.mpr (hc s hs)) (sq_nonneg z))
  have h₄ : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ D s := fun s hs =>
    le_trans (by simp [D,mul_comm] : 0 ≤ D 0) (h₃ (left_mem_Icc.mpr zero_le_one) hs hs.1)
  have h := derivative_nonneg h₁ h₄ (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,zero_mul,one_mul,one_pow,mul_one,add_zero,sub_zero] at h
  linarith

end NonlinearEW.Sharp.Bias
