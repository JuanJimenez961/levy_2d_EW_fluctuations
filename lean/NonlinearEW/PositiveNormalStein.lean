import NonlinearEW.PositiveNormalSums

/-!
# A scale-uniform use of the normal Stein equation

The local Taylor bound and the derivative bound are multiplied by
the variance. As a result the same constants work down to vanishing
variance, with the degenerate case treated separately.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {ι : Type*} {Z : ι → Ω → ℝ} {f : ℝ → ℝ} {ε : ℝ}

def target (s : ℝ) (f : ℝ → ℝ) := ∫ z, f (s*z) ∂gaussianReal 0 1
def c := Stein.factor 1

theorem c_pos : 0 < c := Stein.factor_pos zero_lt_one

theorem target_lip (hf : LipschitzWith 1 f) (s t : ℝ) :
    |target s f - target t f| ≤ |s-t| * Stein.m 1 := by
  have H (s : ℝ) := Stein.lip_int hf ((gaussian_int 1).const_mul s)
  rw [target,target,← integral_sub (H s) (H t),Stein.m,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((H s).sub (H t)).abs ((gaussian_int 1).abs.const_mul _) ?_)
  intro z
  exact (Stein.lip hf _ _).trans_eq (by rw [← sub_mul,abs_mul])

@[simp] theorem target_zero (f : ℝ → ℝ) : target 0 f = f 0 := by simp [target]

theorem rescale_lip (hf : LipschitzWith 1 f) {s : ℝ} (hs : 0 < s) :
    LipschitzWith 1 (fun x => f (s*x) / s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hs]
  rw [div_le_iff₀ hs]
  refine (Stein.lip hf _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hs,mul_comm]

structure Aux (s : ℝ) (f F D : ℝ → ℝ) : Prop where
  pos : 0 < s
  meas : Measurable F
  derivative : Measurable D
  bound : ∀ x, |F x| ≤ c
  boundD : ∀ x, |D x| ≤ c/s
  linear : ∀ x z, |s^2 * (F (x+z)-F x-z*D x)| ≤ c*z^2
  equation : ∀ x, f x - target s f = s^2 * D x - x*F x

theorem aux_exists (hf : LipschitzWith 1 f) {s : ℝ} (hs : 0 < s) :
    ∃ F D, Aux s f F D := by
  obtain ⟨F,D,hF,hD,hf',hd',hq,he⟩ := Stein.solution (v := 1) zero_lt_one (rescale_lip hf hs)
  refine ⟨fun x => F (x/s),fun x => D (x/s)/s,hs,by fun_prop,by fun_prop,
    fun x => hf' _,fun x => ?_,fun x z => ?_,fun x => ?_⟩
  · rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hd' _) hs.le
  · have h := hq (x/s) (z/s)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),add_div,
      show z*(D (x/s)/s) = (z/s)*D (x/s) by ring]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans_eq ?_
    unfold c
    field_simp
  · specialize he (x/s)
    rw [mul_div_cancel₀ _ hs.ne',integral_div,NNReal.coe_one,one_mul,← sub_div] at he
    unfold target
    rw [div_eq_iff hs.ne'] at he
    rw [he]
    field_simp

namespace Aux
variable {s : ℝ} {F D : ℝ → ℝ} (h : Aux s f F D)
include h

theorem slope (x z : ℝ) :
    |s^2 * (D (x+z)-D x)| ≤ 2*c*|z| := by
  by_cases hz : z = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  have hi := h.linear x z
  have hj := h.linear (x+z) (-z)
  rw [add_neg_cancel_right,neg_sq] at hj
  rw [← abs_mul,show s^2 * (D (x+z)-D x) * z =
      s^2*(F (x+z)-F x-z*D x) + s^2*(F x-F (x+z)- -z*D (x+z)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add hi hj).trans_eq ?_)
  rw [mul_assoc (2*c),← sq,sq_abs]; ring

def remainder (F D : ℝ → ℝ) (a x y : ℝ) :=
  a*(D (y+x)-D y) - x*(F (y+x)-F y-x*D y)

theorem remainder_bound (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |(ε*s^2) * remainder F D a x y| ≤
      c * (a*(ε^2+x^2) + (ε^2*x^2+x^4)) := by
  have hc := c_pos
  have he : 2*ε*|x| ≤ ε^2+x^2 := by nlinarith [sq_nonneg (ε-|x|),sq_abs x]
  have hx : ε*|x| * x^2 ≤ ε^2*x^2+x^4 := by
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg x),sq_nonneg (ε*x),sq_nonneg (x^2)]
  rw [remainder,show ε*s^2*(a*(D (y+x)-D y) - x*(F (y+x)-F y-x*D y)) =
    (ε*a)*(s^2*(D (y+x)-D y)) - (ε*x)*(s^2*(F (y+x)-F y-x*D y)) by ring,
    mul_add c]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hε.le ha)]
    refine (mul_le_mul_of_nonneg_left (h.slope y x) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left he (show 0 ≤ c*a by positivity) using 1 <;> ring
  · rw [abs_mul,abs_mul ε,abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left (h.linear y x) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left hx hc.le using 1; ring

end Aux
end NonlinearEW.Positive.Normal
