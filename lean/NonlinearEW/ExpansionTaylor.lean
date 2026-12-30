import NonlinearEW.BiasCalculus

/-! Quadratic approximation of a smooth test with a fractional moment for the remaining increment. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {f d e : ℝ → ℝ} {p C t x z : ℝ}

/-- Bounds on the derivatives through order three. -/
structure Smooth (f d e : ℝ → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  first : ∀ x, HasDerivAt f (d x) x
  second : ∀ x, HasDerivAt d (e x) x
  bd : ∀ x, |d x| ≤ C
  be : ∀ x, |e x| ≤ C
  lip : ∀ x y, |e x - e y| ≤ C * |x-y|

namespace Smooth
variable (h : Smooth f d e C) (hp : 1 < p) (hp' : p ≤ 2)

include h in
lemma move (x y : ℝ) : |f x-f y| ≤ C*|x-y| := Bias.increment h.first h.bd y x

include h in
lemma mixed (u v x : ℝ) : |delta d u v x| ≤ C * |u| * |v| := by
  have h' (s : ℝ) : HasDerivAt (fun s => d (s+u)-d s) (e (s+u)-e s) s :=
    (HasDerivAt.comp_add_const s u (h.second (s+u))).sub (h.second s)
  have hb (s : ℝ) : |e (s+u)-e s| ≤ C * |u| := by
    simpa only [add_sub_cancel_left] using h.lip (s+u) s
  simpa only [delta,add_sub_cancel_left] using Bias.increment h' hb x (x+v)

include h hp hp' in
lemma derivative (x z : ℝ) :
    |d (x+z)-d x| ≤ 2*C * |z|^(p-1) := by
  rcases le_total |z| 1 with he|he
  · have h₁ : |d (x+z)-d x| ≤ C * |z| := by
      simpa only [add_sub_cancel_left] using Bias.increment h.second h.be x (x+z)
    exact h₁.trans (mul_le_mul (by linarith [h.nn])
      (show |z| ≤ |z|^(p-1) by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg z) he
          (show 0 ≤ p-1 by linarith) (show p-1 ≤ 1 by linarith)) (abs_nonneg _)
      (by linarith [h.nn]))
  refine ((abs_sub _ _).trans (add_le_add (h.bd _) (h.bd _))).trans ?_
  rw [← two_mul]
  exact le_mul_of_one_le_right (by linarith [h.nn]) (Real.one_le_rpow he (by linarith))

include h in
lemma quadratic_abs (x z : ℝ) :
    |f (x+z)-f x-z*d x| ≤ C/2*z^2 := by
  apply abs_le.mpr
  constructor
  · have hx := Bias.quadratic h.first h.second x z (C:=-C)
      (fun _ _ => (abs_le.mp (h.be _)).1)
    linarith only [hx]
  · have hx := Bias.quadratic (f:=fun x => -f x) (d:=fun x => -d x) (e:=fun x => -e x)
      (fun t => (h.first t).neg) (fun t => (h.second t).neg) x z (C:=-C)
      (fun _ _ => neg_le_neg (abs_le.mp (h.be _)).2)
    linarith only [hx]

include h hp hp' in
lemma remainder (x z : ℝ) : |f (x+z)-f x-z*d x| ≤ 2*C*|z|^p := by
  rcases le_total |z| 1 with he|he
  · have hx : z^2 ≤ |z|^p := by
      rw [←sq_abs,←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) he
        (zero_lt_one.trans hp).le hp'
    exact (h.quadratic_abs x z).trans (mul_le_mul (by linarith [h.nn]) hx (sq_nonneg _)
      (by linarith [h.nn]))
  have hx := h.move (x+z) x
  rw [add_sub_cancel_left] at hx
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hs : |z| ≤ |z|^p := Real.self_le_rpow_of_one_le he hp.le
  linarith only [hx, mul_le_mul_of_nonneg_left hs h.nn,
    mul_le_mul_of_nonneg_left (h.bd x) (abs_nonneg z)]

include h in
lemma cubic (x z : ℝ) :
    |f (x+z)-f x-z*d x-z^2/2*e x| ≤ C/2*|z|^3 := by
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      |e (x+s*z)-e x| ≤ C*|z| := by
    have he := h.lip (x+s*z) x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hs.1] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) hs.2) h.nn)
  rw [pow_succ |z| 2, sq_abs]
  apply abs_le.mpr
  constructor
  · have hx := Bias.quadratic h.first h.second x z (C:=e x-C*|z|)
      (fun s hs => by linarith only [(abs_le.mp (hb s hs)).1])
    linarith only [hx]
  · have hx := Bias.quadratic (f:=fun x => -f x) (d:=fun x => -d x) (e:=fun x => -e x)
      (fun t => (h.first t).neg) (fun t => (h.second t).neg) x z (C:=-e x-C*|z|)
      (fun s hs => by linarith only [(abs_le.mp (hb s hs)).2])
    linarith only [hx]

end Smooth

end NonlinearEW.Sharp.Expansion
