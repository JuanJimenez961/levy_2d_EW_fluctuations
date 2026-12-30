import NonlinearEW.OrderedDefect

/-!
# From the additive to the multiplicative central limit theorem

On rows with small cubic sum every factor is positive. A Taylor
estimate for the logarithm on those rows gives a quantitative
bounded Lipschitz comparison. On the exceptional rows only the
uniform bound on the test is needed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
open Real
variable {V δ ε d B : ℝ} {f : ℝ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {J : ℕ}

lemma log_taylor {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1+x) - (x - x^2/2)| ≤ 2*|x|^3 := by
  have hh := abs_log_sub_add_sum_range_le (x:=-x)
    (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at hh
  refine (Eq.trans_le ?_ hh).trans ?_
  · congr 1
    ring
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ |x|^3 by positivity)]

lemma exp_taylor {x y : ℝ} (hx : 0 < x) (h : |log x - y| ≤ δ) (hδ : δ ≤ 1) :
    |x - exp y| ≤ 2*δ*(1+x^2) := by
  have he : exp y = exp (y-log x)*x := by rw [exp_sub,exp_log hx,div_mul_cancel₀ _ hx.ne']
  rw [he,show x - exp (y-log x)*x = (1-exp (y-log x))*x by ring,
    abs_mul,abs_of_pos hx,abs_sub_comm]
  rw [abs_sub_comm] at h
  have hd := (abs_nonneg _).trans h
  exact mul_le_mul ((abs_exp_sub_one_le (h.trans hδ)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)))
    (by nlinarith [sq_nonneg (x-1)]) hx.le (by positivity)

def rowExp (Z : ℕ → Ω → ℝ) (J : ℕ) (V : ℝ) (ω : Ω) :=
  exp ((∑ j ∈ Finset.range J, Z j ω) - V/2)

omit [MeasurableSpace Ω] in
lemma product_taylor {ω : Ω} (hc : 8*cubes Z J ω < 1)
    (he : 2*cubes Z J ω + |squares Z J ω - V| ≤ δ) (hd : δ ≤ 1) :
    |productOf Z J ω - rowExp Z J V ω| ≤ 2*δ*(1+(productOf Z J ω)^2) := by
  have hs (j) (hj : j ∈ Finset.range J) : |Z j ω| ≤ 1/2 := by
    by_contra! hf
    have ht : |Z j ω|^3 ≤ cubes Z J ω :=
      Finset.single_le_sum (f:=fun i => |Z i ω|^3) (fun _ _ => by positivity) hj
    linarith [pow_le_pow_left₀ (by norm_num) hf.le 3]
  have hp (j) (hj : j ∈ Finset.range J) : 0 < 1+Z j ω := by
    linarith [(abs_le.mp (hs j hj)).1]
  refine exp_taylor (Finset.prod_pos hp) ?_ hd
  rw [productOf,log_prod (fun j hj => (hp j hj).ne')]
  let u := ∑ j ∈ Finset.range J, Z j ω
  let a := ∑ j ∈ Finset.range J, (Z j ω - Z j ω ^ 2/2)
  refine (abs_sub_le _ a _).trans (le_trans (add_le_add ?_ ?_) he)
  · unfold a
    rw [← Finset.sum_sub_distrib,cubes,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      log_taylor (hs j hj))
  · have ha : a = u - squares Z J ω / 2 := by
      unfold a u squares
      rw [Finset.sum_div,← Finset.sum_sub_distrib]
    change |a-(u-V/2)| ≤ _
    rw [ha,show u - squares Z J ω / 2 - (u - V/2) = -(squares Z J ω - V)/2 by ring,
      abs_div,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [abs_nonneg (squares Z J ω - V)]

omit [MeasurableSpace Ω] in
theorem test_taylor (hf : UnitTest f B) (hd : 0 < δ) (hd' : δ ≤ 1)
    (Z : ℕ → Ω → ℝ) (J : ℕ) (V : ℝ) (ω : Ω) :
    |f (productOf Z J ω) - f (rowExp Z J V ω)| ≤ 2*δ*(1+(productOf Z J ω)^2) +
      2*B * (8*cubes Z J ω + (2*cubes Z J ω + |squares Z J ω - V|)/δ) := by
  have hb := hf.nn
  have hc := cubes_nn Z J ω
  by_cases hh : 8*cubes Z J ω + (2*cubes Z J ω + |squares Z J ω - V|)/δ < 1
  · have h₁ : 8*cubes Z J ω < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh
    have h₂ : 2*cubes Z J ω + |squares Z J ω - V| ≤ δ :=
      (div_le_one hd).mp (le_trans (le_add_of_nonneg_left (by positivity)) hh.le)
    exact (Stein.lip hf.lip _ _).trans ((product_taylor h₁ h₂ hd').trans
      (le_add_of_nonneg_right (by positivity)))
  · exact (hf.osc _ _).trans ((le_mul_of_one_le_right (by positivity) (not_lt.mp hh)).trans
      (le_add_of_nonneg_left (by positivity)))

end NonlinearEW.Ordered
