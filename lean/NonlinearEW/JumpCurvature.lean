import NonlinearEW.JumpIdentity

/-! A convex test of linear growth. The exact secant identity supplies
a quantitative remainder on every bounded interval. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}

namespace Root
def f (x : ℝ) := Real.sqrt (1+x^2)
lemma pos (x : ℝ) : 0 < f x := Real.sqrt_pos_of_pos (by positivity)
lemma sq (x : ℝ) : f x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)
@[simp] lemma zero : f 0 = 1 := by simp [f]
lemma lower (x : ℝ) : |x| ≤ f x := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
lemma upper (x : ℝ) : f x ≤ 1+|x| := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_abs x,abs_nonneg x]⟩

def test : Smooth where
  f := f
  df x := x/f x
  deriv x := by
    have hd := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by dsimp; positivity)
    convert hd using 1
    · rfl
    · simp [f]; ring
  cont := continuous_id.div (by fun_prop) (fun x => (pos x).ne')
  K := 1
  nn := zero_le_one
  bound x := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pos x)]
    exact (div_le_iff₀ (pos x)).mpr (by simpa using lower x)

lemma square_identity (x y : ℝ) :
    (f x * f y)^2 - (1+x*y)^2 = (y-x)^2 := by
  rw [mul_pow,sq,sq]
  ring

lemma tilt (x y : ℝ) : |1 + x*y| ≤ f x * f y := by
  have h₁ : 0 ≤ f x * f y := mul_nonneg (pos x).le (pos y).le
  nlinarith [square_identity x y,sq_nonneg (y-x),sq_abs (1+x*y)]

lemma rem_identity (x z : ℝ) : f x * test.rem x z = f x * f (x+z) - (1+x*(x+z)) := by
  change f x * (f (x+z) - f x - x/f x * z) = _
  have h : f x * (x / f x) = x := mul_div_cancel₀ x (pos x).ne'
  rw [mul_sub,mul_sub,← mul_assoc (f x) (x/f x),h]
  nlinarith [sq x]

lemma nonneg (x z : ℝ) : 0 ≤ test.rem x z := by
  apply nonneg_of_mul_nonneg_right _ (pos x)
  rw [rem_identity]
  exact sub_nonneg.mpr ((le_abs_self _).trans (tilt _ _))

def cost (R : ℝ) := 2*(1+R)^2*(2+R)
lemma cost_pos {R : ℝ} (h : 0 ≤ R) : 0 < cost R := by unfold cost; positivity

theorem curvature {x z R : ℝ} (hx : |x| ≤ R) (hz : |z| ≤ 1) :
    z^2 ≤ cost R * test.rem x z := by
  have hx' := (upper x).trans (add_le_add (le_refl 1) hx)
  have hy' : f (x+z) ≤ 2+R := by linarith [upper (x+z),abs_add_le x z]
  have h1 := (abs_nonneg _).trans hx
  have hid : z^2 = (f x * f (x+z) + (1+x*(x+z))) * (f x * test.rem x z) := by
    rw [rem_identity,← sq_sub_sq, square_identity,add_sub_cancel_left]
  rw [hid,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg _ _)
  have ht := (le_abs_self _).trans (tilt x (x+z))
  calc
    _ ≤ (2*(f x * f (x+z))) * f x :=
      mul_le_mul_of_nonneg_right (by linarith) (pos x).le
    _ ≤ (2*((1+R)*(2+R))) * (1+R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hx' hy' (pos _).le (by positivity)) (by norm_num)) hx'
        (pos _).le (by positivity)
    _ = cost R := by unfold cost; ring

end Root
end NonlinearEW.Compensator
