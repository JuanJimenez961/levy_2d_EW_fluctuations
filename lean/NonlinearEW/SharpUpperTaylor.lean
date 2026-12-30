import NonlinearEW.SharpSecondTangentBound

/-!
# Taylor bounds for the Stein solution at fractional powers
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

/-- Uniform Stein bounds for one real test. -/
structure Factors (F H : ℝ → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  mf : Measurable F
  mh : Measurable H
  bf : ∀ x, |F x| ≤ C
  bh : ∀ x, |H x| ≤ C
  taylor : ∀ x u, |F (x+u) - F x - u * H x| ≤ C * u^2

lemma rpow_mul_one (x : ℝ) (hp : 1 ≤ p) :
    |x| ^ (p-1) * |x| = |x| ^ p := by
  have h := Real.rpow_add_of_nonneg (abs_nonneg x) (sub_nonneg.mpr hp) zero_le_one
  rwa [sub_add_cancel,Real.rpow_one,eq_comm] at h

lemma young (x y : ℝ) (hp : 1 ≤ p) :
    |x| ^ (p-1) * |y| ≤ |x| ^ p + |y| ^ p := by
  rcases le_total |x| |y| with h|h
  · refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg x)
      h (sub_nonneg.mpr hp)) (abs_nonneg y)).trans ?_
    rw [rpow_mul_one y hp]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
    rw [rpow_mul_one x hp]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

namespace Factors
variable {F H : ℝ → ℝ} (h : Factors F H C)
include h

lemma lip (x u : ℝ) : |F (x+u)-F x| ≤ 2*C*|u| := by
  have hn := h.nn
  by_cases hu : |u| ≤ 1
  · have h₁ := abs_sub_le (F (x+u)-F x) (u*H x) 0
    rw [sub_zero,sub_zero,abs_mul] at h₁
    refine h₁.trans ((add_le_add (h.taylor x u)
      (mul_le_mul_of_nonneg_left (h.bh x) (abs_nonneg u))).trans ?_)
    rw [← sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg u)) hn]
  · exact (delta_bound h.bf u x).trans (by nlinarith)

lemma deriv_lip (x u : ℝ) : |H (x+u) - H x| ≤ 2*C*|u| := by
  by_cases hu : u = 0
  · simp [hu]
  have h₁ := h.taylor x u
  have h₂ := h.taylor (x+u) (-u)
  rw [add_neg_cancel_right,neg_sq] at h₂
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hu)
  rw [← abs_mul,show u * (H (x+u) - H x) = (F (x+u)-F x-u*H x) +
    (F x - F (x+u) - -u*H (x+u)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← sq_abs]
  ring

private lemma fractional {U : ℝ → ℝ} (hU : ∀ x, |U x| ≤ C)
    (hL : ∀ x u, |U (x+u) - U x| ≤ 2*C*|u|) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (x u : ℝ) : |U (x+u)-U x| ≤ 2*C*|u|^(p-1) := by
  have hn := h.nn
  rcases le_total |u| 1 with hu|hu
  · refine (hL x u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Real.rpow_one |u|).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hu (sub_nonneg.mpr hp) (by linarith))
  · refine (delta_bound hU u x).trans ?_
    have h₁ := Real.one_le_rpow hu (sub_nonneg.mpr hp)
    nlinarith

lemma increment (hp : 1 ≤ p) (hp₂ : p ≤ 2) (x u : ℝ) :
    |F (x+u)-F x| ≤ 2*C*|u|^(p-1) := h.fractional h.bf h.lip hp hp₂ x u

lemma deriv_increment (hp : 1 ≤ p) (hp₂ : p ≤ 2) (x u : ℝ) :
    |H (x+u)-H x| ≤ 2*C*|u|^(p-1) := h.fractional h.bh h.deriv_lip hp hp₂ x u

lemma remainder (hp : 1 ≤ p) (hp₂ : p ≤ 2) (x u : ℝ) :
    |F (x+u)-F x-u*H x| ≤ 3*C*|u|^p := by
  have hn := h.nn
  rcases le_total |u| 1 with hu|hu
  · refine (h.taylor x u).trans ?_
    rw [← sq_abs,← Real.rpow_two]
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hu
      (zero_le_one.trans hp) hp₂) (by positivity) (by positivity)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (h.lip x u) (mul_le_mul_of_nonneg_left (h.bh x) (abs_nonneg u))).trans ?_
    rw [show 2*C*|u|+|u| * C = 3*C*|u| by ring]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hu hp)) (by positivity)

private lemma mixed_aux (u v x : ℝ) (hu : |u| ≤ |v|) :
    |delta F u v x| ≤ 4*C*|u| * |v| := by
  have hn := h.nn
  let E := fun x => F (x+u)-F x-u*H x
  have he : delta F u v x = (E (x+v)-E x) + u*(H (x+v)-H x) := by
    unfold delta E
    ring
  rw [he]
  have h₁ : |u*(H (x+v)-H x)| ≤ |u| * (2*C*|v|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.deriv_lip x v) (abs_nonneg u)
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (h.taylor (x+v) u) (h.taylor x u))) h₁).trans ?_)
  rw [← sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg u)) hn]

lemma mixed (u v x : ℝ) : |delta F u v x| ≤ 4*C*|u| * |v| := by
  rcases le_total |u| |v| with hu|hu
  · exact h.mixed_aux u v x hu
  · rw [show delta F u v x = delta F v u x by unfold delta; rw [add_right_comm x v]; ring,
      mul_right_comm]
    exact h.mixed_aux v u x hu

end Factors

end NonlinearEW.Sharp
