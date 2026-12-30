import NonlinearEW.ExpansionTaylor

/-! A deterministic error bound before taking expectations. The parameter t controls both mixed terms. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {f d e : ℝ → ℝ} {p C t x z : ℝ}

lemma mixed_product (hp : 1 < p) (hp' : p ≤ 2) (ht : 0 < t) (ht' : t ≤ 1) (x z : ℝ) :
    t * (|x| * |z|^(p-1)) ≤ t^2 * |z|^p + |x|^p := by
  have hp₁ : 0 ≤ p-1 := by linarith
  rcases le_total |x| (t*|z|) with h|h
  · refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |z|^(p-1))) ht.le) ?_
    rw [mul_assoc t |z|]
    have he (x : ℝ) : |x| * |x|^(p-1) = |x|^p := by
      nth_rw 1 [← Real.rpow_one |x|]
      rw [←Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hp₁,add_sub_cancel]
    rw [he,←mul_assoc,←sq]
    exact le_add_of_nonneg_right (by positivity)
  · have ht₁ : t ≤ t^(p-1) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht.le ht'
        hp₁ (show p-1 ≤ 1 by linarith)
    have he : t * |z|^(p-1) ≤ |x|^(p-1) := by
      refine (mul_le_mul_of_nonneg_right ht₁ (by positivity : 0 ≤ |z|^(p-1))).trans ?_
      rw [← Real.mul_rpow ht.le (abs_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) h hp₁
    rw [mul_left_comm t]
    refine le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_left he
      (abs_nonneg x)).trans_eq ?_)
    nth_rw 1 [←Real.rpow_one |x|]
    rw [←Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hp₁, add_sub_cancel]

def rest (f d e : ℝ → ℝ) (y j z w : ℝ) :=
  f y - f j - z*d j - z^2/2*e j - w*d j

lemma cubic_mixed (z t : ℝ) : t * |z|^3 ≤ t^2*z^2 + z^4 := by
  rw [pow_succ |z| 2,sq_abs]
  nlinarith [sq_nonneg (t*|z|-z^2),show (t*|z|)^2=t^2*z^2 by rw [mul_pow,sq_abs],
    sq_nonneg (t*|z|),sq_nonneg (z^2)]

lemma point_bound (h : Smooth f d e C) (hp : 1 < p) (hp' : p ≤ 2)
    (ht : 0 < t) (ht' : t ≤ 1) (y j s z : ℝ) :
    t * |rest f d e y j z (y-j-s)| ≤
      C*(4*|y-j-s|^p + 2*t^2*|s|^p + t*|s-z| + t^2*z^2 + z^4) := by
  let w := y-j-s
  have ha := h.remainder hp hp' (j+s) w
  rw [show j+s+w = y by unfold w; ring] at ha
  have hb := h.derivative hp hp' j s
  have hc := h.move (j+s) (j+z)
  rw [add_sub_add_left_eq_sub] at hc
  have hd := h.cubic j z
  have hi : rest f d e y j z (y-j-s) =
      (f y-f (j+s)-w*d (j+s)) + w*(d (j+s)-d j) +
      (f (j+s)-f (j+z)) + (f (j+z)-f j-z*d j-z^2/2*e j) := by
    unfold rest w;ring
  rw [hi]
  have hx : |w*(d (j+s)-d j)| ≤ |w| * (2*C*|s|^(p-1)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (mixed_product hp hp' ht ht' w s) h.nn
  have hy := mul_le_mul_of_nonneg_left (cubic_mixed z t) h.nn
  change _ ≤ C*(4*|w|^p + 2*t^2*|s|^p + t*|s-z| + t^2*z^2 + z^4)
  calc
    _ ≤ t*((2*C*|w|^p + |w| * (2*C*|s|^(p-1)) + C*|s-z|) + C/2*|z|^3) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ha hx)) hc)) hd)) ht.le
    _ ≤ _ := by
      have hn := mul_le_mul_of_nonneg_right ht' (mul_nonneg h.nn
        (by positivity : 0 ≤ |w|^p))
      linarith only [hm,hy,hn,show 0 ≤ C*t*|z|^3 from mul_nonneg (mul_nonneg h.nn ht.le)
        (by positivity)]

end NonlinearEW.Sharp.Expansion
