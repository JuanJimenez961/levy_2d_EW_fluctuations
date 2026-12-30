import NonlinearEW.SharpSecondMarks

/-!
# Pointwise interpolation for a localized square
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
namespace Thin

variable {d r : ℝ}

variable {u v x j K R s : ℝ}

/-- Amplitude localization for the nonlinear tail and the matching linear observable. -/
def boundedSquare (R x j : ℝ) :=
  if |j| ≤ R ∧ |x| ≤ R then x^2 else 0

lemma boundedSquare_nn (R x j : ℝ) : 0 ≤ boundedSquare R x j := by
  unfold boundedSquare
  split <;> positivity

lemma boundedSquare_le (R x j : ℝ) : boundedSquare R x j ≤ R^2 := by
  unfold boundedSquare
  split
  next h =>
    rw [←sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h.2 _
  · exact sq_nonneg _

lemma boundedSquare_int {X J : Ω → ℝ} (R : ℝ) (hx : Measurable X) (hj : Measurable J) :
    Integrable (fun ω => boundedSquare R (X ω) (J ω)) P := by
  have hm : MeasurableSet {ω | |J ω| ≤ R ∧ |X ω| ≤ R} :=
    (measurableSet_le hj.norm measurable_const).inter (measurableSet_le hx.norm measurable_const)
  have hb : Measurable (fun ω => boundedSquare R (X ω) (J ω)) :=
    Measurable.ite hm (hx.pow_const _) measurable_const
  exact (integrable_const (R^2)).mono' hb.aestronglyMeasurable (ae_of_all _ fun ω =>
    (Real.norm_of_nonneg (boundedSquare_nn R (X ω) (J ω))).le.trans
      (boundedSquare_le R (X ω) (J ω)))

lemma root_power (hu : 0 ≤ u) (hp : 3/2 ≤ p) :
    u * Real.sqrt u ≤ 1 + u^p := by
  rcases le_total u 1 with hs|hs
  · exact ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hs).trans (Real.sqrt_le_one.mpr hs)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hu _))
  · have he : u * Real.sqrt u = u^((3:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow,show (3:ℝ)/2 = 1 + 1/2 by norm_num,
        Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num),Real.rpow_one]
    exact he.le.trans ((Real.rpow_le_rpow_of_exponent_le hs hp).trans
      (le_add_of_nonneg_left zero_le_one))

lemma product_tails (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : 1 ≤ K) (hp : 3/2 ≤ p) :
    K * (u*v) ≤ 1 + u^p + v^4 + K^12 := by
  have hk := zero_le_one.trans hK
  rw [mul_left_comm]
  by_cases h : K*v ≤ Real.sqrt u
  · exact (mul_le_mul_of_nonneg_left h hu).trans ((root_power hu hp).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  have hs := (Real.sqrt_le_iff.mp (le_of_not_ge h)).2
  have h₀ : 0 ≤ 1 + u^p := by positivity
  calc
    _ ≤ (K*v)^2 * (K*v) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = K^3 * v^3 := by ring
    _ ≤ _ := by
      rcases le_total (K^3) v with ht|ht
      · have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ v^3 by positivity)
        rw [show v*v^3=v^4 by ring] at he
        exact he.trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right (by positivity)))
      · have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ht 3)
          (show 0 ≤ K^3 by positivity)
        rw [show K^3 * (K^3)^3 = K^12 by ring] at he
        exact he.trans (le_add_of_nonneg_left (by positivity))



lemma outside (hK : 1 ≤ K) (hp : 3/2 ≤ p) (hx : |x| ≤ |u|)
    (h : ¬ (|j| ≤ K^12 ∧ |x| ≤ K^12)) : K^12 ≤ |u|^p + j^2 := by
  have ht : 1 ≤ K^12 := one_le_pow₀ hK
  by_cases hj : |j| ≤ K^12
  · have h' := (le_of_not_ge (show ¬ |x| ≤ K^12 from fun hn => h ⟨hj,hn⟩)).trans hx
    exact (h'.trans (Real.self_le_rpow_of_one_le (ht.trans h') (by linarith))).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have h' := le_of_not_ge hj
    rw [←sq_abs j,sq]
    exact (h'.trans (le_mul_of_one_le_left (abs_nonneg j) (ht.trans h'))).trans
      (le_add_of_nonneg_left (by positivity))

lemma dense_point {G : ℝ} (hK : 1 ≤ K) (hp : 3/2 ≤ p) (hx : |x| ≤ |u|)
    (he : x^2/G = u^2) (v j : ℝ) :
    K * (u*v) ≤ 1 + 2*|u|^p + |v|^4 + j^2 +
      K^2 * (boundedSquare (K^12) x j / G) := by
  have hk := zero_le_one.trans hK
  have hu : 0 ≤ |u|^p := by positivity
  by_cases h : |j| ≤ K^12 ∧ |x| ≤ K^12
  · rw [boundedSquare,ite_eq_left h,he,
      show |v|^4 = v^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]]
    have hs : v^2 ≤ 1 + v^4 := by nlinarith [sq_nonneg (1-v^2)]
    have hs' : K * (u*v) ≤ K^2 * u^2 + v^2 :=
      by nlinarith [sq_nonneg (K*u-v),sq_nonneg (K*u),sq_nonneg v]
    linarith [sq_nonneg j]
  · rw [boundedSquare,ite_eq_right h,zero_div,mul_zero,add_zero]
    have ht : u*v ≤ |u| * |v| := (le_abs_self _).trans_eq (abs_mul _ _)
    refine (mul_le_mul_of_nonneg_left ht hk).trans ((product_tails (abs_nonneg _)
      (abs_nonneg _) hK hp).trans ?_)
    linarith [outside hK hp hx h]


end Thin

end NonlinearEW.Sharp
