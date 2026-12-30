import NonlinearEW.SteinBounds

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

def factor (v : ℝ≥0) := bnd v + (2*bnd v+1)/(v:ℝ)

theorem factor_pos (hv : 0<v) : 0 < factor v := by
  have hm := m_nonneg v
  have hp := pos hv 1
  have hp' : 0 < (v:ℝ) := hv
  unfold factor bnd c₁ c₀
  positivity

theorem bnd_le (hv : 0<v) : bnd v ≤ factor v := by
  have hm := m_nonneg v
  have hp := pos hv 1
  have hp' : 0 < (v:ℝ) := hv
  apply le_add_of_nonneg_right
  unfold bnd c₁ c₀
  positivity

theorem slope_lip (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) (x y : ℝ) :
    |slope v f x - slope v f y| ≤ factor v * |x-y| := by
  have hp : 0 < (v:ℝ) := hv
  have aux : |x*sol v f x - y*sol v f y| ≤ 2*bnd v*|x-y| := by
    have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
        HasDerivWithinAt (fun r => r*sol v f r) (sol v f t+t*slope v f t) univ t := by
      simpa using! ((hasDerivAt_id' t).mul (sol_deriv hv hf t)).hasDerivWithinAt (s := univ)
    have hb (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
        ‖sol v f t+t*slope v f t‖ ≤ 2*bnd v := by
      rw [Real.norm_eq_abs,two_mul]
      obtain ⟨h₁,_,h₂⟩ := sol_bounds hv hf hc t
      exact (abs_add_le _ _).trans (add_le_add h₁ (by rw [abs_mul]; exact h₂))
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (mem_univ y) (mem_univ x)
  rw [slope,slope,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add aux (lip hf x y)).trans
  have hn := (abs_nonneg _).trans (sol_bounds hv hf hc x).1
  unfold factor
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hn hp.le) (abs_nonneg (x-y))]

theorem quadratic (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) (x z : ℝ) :
    |sol v f (x+z)-sol v f x-z*slope v f x| ≤ factor v*z^2 := by
  have hd (t : ℝ) (_ : t ∈ uIcc x (x+z)) :
      HasDerivWithinAt (fun r => sol v f r - r*slope v f x)
        (slope v f t-slope v f x) (uIcc x (x+z)) t := by
    simpa using! ((sol_deriv hv hf t).sub ((hasDerivAt_id' t).mul_const (slope v f x))).hasDerivWithinAt
      (s := uIcc x (x+z))
  have hb (t : ℝ) (ht : t ∈ uIcc x (x+z)) :
      ‖slope v f t-slope v f x‖ ≤ factor v * |z| := by
    have hl := Real.dist_left_le_of_mem_uIcc ht
    rw [dist_comm x t,Real.dist_eq, Real.dist_eq,sub_add_cancel_left,abs_neg] at hl
    exact (slope_lip hv hf hc t x).trans (mul_le_mul_of_nonneg_left hl (factor_pos hv).le)
  have h := (convex_uIcc x (x+z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left,mul_assoc,← sq,sq_abs] at h
  convert! h using 2
  ring

/-- Gaussian Stein equation and simultaneous bounds uniform over all unit Lipschitz tests. -/
theorem solution (hv : 0<v) (hf : LipschitzWith 1 f) :
    ∃ F D : ℝ → ℝ, Measurable F ∧ Measurable D ∧
      (∀ x, |F x| ≤ factor v) ∧ (∀ x, |D x| ≤ factor v) ∧
      (∀ x z, |F (x+z)-F x-z*D x| ≤ factor v * z^2) ∧
      ∀ x, f x-(∫ y, f y ∂gaussianReal 0 v) = (v:ℝ)*D x - x*F x := by
  let g := fun x => f x-(∫ y, f y ∂gaussianReal 0 v)
  have hl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g,Real.dist_eq,sub_sub_sub_cancel_right,NNReal.coe_one,one_mul]
    exact lip hf x y
  have hc : ∫ t, g t ∂gaussianReal 0 v = 0 := by
    unfold g
    rw [integral_sub (lip_int hf (gaussian_int v)) (integrable_const _)]
    simp
  have hF : Continuous (sol v g) := continuous_iff_continuousAt.mpr fun x =>
    (sol_deriv hv hl x).continuousAt
  have hg := hl.continuous
  refine ⟨sol v g,slope v g,hF.measurable,by unfold slope; fun_prop,
    fun x => (sol_bounds hv hl hc x).1.trans (bnd_le hv),
    fun x => (sol_bounds hv hl hc x).2.1.trans (bnd_le hv),
    quadratic hv hl hc,fun x => ?_⟩
  have hp : 0 < (v:ℝ) := hv
  unfold slope
  change g x = _
  field_simp
  ring
end Stein
end NonlinearEW
