import NonlinearEW.SharpSecondDensePoint

/-!
# A uniform interpolation lemma for a power bound, a fourth-moment witness and a linear coordinate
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

variable {G A B H c K : ℝ} {X U V J : Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma normalize (hG : 0 < G) (h : Power P p X C) :
    Power P p (fun ω => X ω / Real.sqrt G) (C / (Real.sqrt G)^p) := by
  have hs := Real.sqrt_pos.mpr hG
  constructor
  · simp_rw [abs_div,abs_of_pos hs,Real.div_rpow (abs_nonneg _) hs.le]
    exact h.integ.div_const _
  · simp_rw [abs_div,abs_of_pos hs,Real.div_rpow (abs_nonneg _) hs.le,integral_div]
    exact div_le_div_of_nonneg_right h.bound (by positivity)

omit [IsProbabilityMeasure P] in
lemma normalize_first (hG : 0 < G) (hG' : G ≤ 1) (hp : p ≤ 2) (hA : 0 ≤ A)
    (h : Power P p X (A*G)) :
    Power P p (fun ω => X ω / Real.sqrt G) A := by
  have hs := Real.sqrt_pos.mpr hG
  refine (normalize hG h).mono ((div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left ?_ hA))
  have he := Real.rpow_le_rpow_of_exponent_ge hs (Real.sqrt_le_one.mpr hG') hp
  rwa [Real.rpow_two,Real.sq_sqrt hG.le] at he

omit [IsProbabilityMeasure P] in
lemma normalize_fourth (hG : 0 < G) (h : Power P 4 X (B*G^2)) :
    Power P 4 (fun ω => X ω / Real.sqrt G) B := by
  have he : Real.sqrt G ^ (4:ℝ) = G^2 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hG.le]
  exact (normalize hG h).mono (by rw [he,mul_div_cancel_right₀ _ (by positivity)])

lemma dense_integral (hG : 0 < G) (hK : 1 ≤ K) (hp : 3/2 ≤ p)
    (hx : Measurable X) (hj : Measurable J)
    (hu : Power P p U A) (hv : Power P 4 V B)
    (hJ : Integrable (fun ω => J ω ^ 2) P) (hH : (∫ ω, J ω ^ 2 ∂P) ≤ H)
    (hi : Integrable (fun ω => U ω * V ω) P)
    (hc : c ≤ ∫ ω, U ω * V ω ∂P)
    (hr : ∀ ω, |X ω| ≤ |U ω|) (he : ∀ ω, X ω ^ 2 / G = U ω ^ 2)
    (hm : 2 + 2*A + B + H ≤ K*c) :
    (K^2)⁻¹ * G ≤ ∫ ω, boundedSquare (K^12) (X ω) (J ω) ∂P := by
  have hk := zero_lt_one.trans_le hK
  have hV := hv.integ
  have hb := hv.bound
  simp only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hV hb
  have hz := ((boundedSquare_int (P:=P) (K^12) hx hj).div_const G).const_mul (K^2)
  have ht := integral_mono (hi.const_mul K)
    (((((integrable_const (1:ℝ)).add (hu.integ.const_mul 2)).add hV).add hJ).add hz)
      (fun ω => dense_point hK hp (hr ω) (he ω) (V ω) (J ω))
  rw [integral_add' ((((integrable_const (1:ℝ)).add (hu.integ.const_mul 2)).add hV).add hJ) hz,
    integral_add' (((integrable_const (1:ℝ)).add (hu.integ.const_mul 2)).add hV) hJ,
    integral_add' ((integrable_const (1:ℝ)).add (hu.integ.const_mul 2)) hV,
    integral_add' (integrable_const (1:ℝ)) (hu.integ.const_mul 2)] at ht
  simp only [integral_const_mul,integral_div,integral_const,
    probReal_univ,one_smul] at ht
  have hkc := hm.trans (mul_le_mul_of_nonneg_left hc hk.le)
  have ha := hu.bound
  rw [←le_div_iff₀ hG,inv_eq_one_div,div_le_iff₀' (by positivity : 0 < K^2)]
  linarith



def radiusScale (A B H c : ℝ) := max 1 ((2 + 2*A + B + H) / c)

lemma radiusScale_ge (A B H c : ℝ) : 1 ≤ radiusScale A B H c := le_max_left _ _

/-- On both coordinates restricted to a fixed bounded range, the nonlinear remainder
retains a second moment of order G. The witness may depend on all parameters. -/
theorem dense {W : Ω → ℝ} (hG : 0 < G) (hG' : G ≤ 1) (hp : 3/2 ≤ p)
    (hp' : p ≤ 2) (hA : 0 ≤ A) (hc : 0 < c)
    (hx : Measurable X) (hj : Measurable J) (hu : Power P p X (A*G))
    (hv : Power P 4 W (B*G^2)) (hJ : Integrable (fun ω => J ω ^ 2) P)
    (hH : (∫ ω, J ω ^ 2 ∂P) ≤ H)
    (hi : Integrable (fun ω => X ω * W ω) P)
    (hl : c*G ≤ ∫ ω, X ω * W ω ∂P) :
    (radiusScale A B H c ^ 2)⁻¹ * G ≤
      ∫ ω, boundedSquare (radiusScale A B H c ^ 12) (X ω) (J ω) ∂P := by
  have hs := Real.sqrt_pos.mpr hG
  have he (ω : Ω) : X ω / Real.sqrt G * (W ω / Real.sqrt G) = X ω * W ω / G := by
    rw [div_mul_div_comm,←sq,Real.sq_sqrt hG.le]
  refine dense_integral hG (radiusScale_ge A B H c) hp hx hj
    (normalize_first hG hG' hp' hA hu) (normalize_fourth hG hv)
    hJ hH ?_ ?_ ?_ ?_ ((div_le_iff₀ hc).mp (le_max_right _ _))
  · simp_rw [he]
    exact hi.div_const _
  · simp_rw [he,integral_div]
    exact (le_div_iff₀ hG).mpr hl
  · intro ω
    rw [abs_div,abs_of_pos hs,le_div_iff₀ hs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sqrt_le_one.mpr hG')
  · intro ω
    rw [div_pow,Real.sq_sqrt hG.le]


end Thin

end NonlinearEW.Sharp
