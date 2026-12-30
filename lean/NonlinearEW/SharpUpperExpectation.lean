import NonlinearEW.SharpUpperTaylor

/-!
# Fractional moment estimates inside the Stein identity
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

section
omit [IsProbabilityMeasure P]
variable {X U V J : Ω → ℝ} {A B m : ℝ} {F H : ℝ → ℝ}

lemma add_power_real (x y : ℝ) (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    |x+y| ^ p ≤ 2 * (|x| ^ p + |y| ^ p) := by
  have h := sub_power_bound x y hp hp₂
  have hp₀ := zero_le_one.trans hp
  have hh := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness : ‖x‖ₑ^p ≠ ∞) (by finiteness : ‖y‖ₑ^p ≠ ∞)] at hh
  simp only [← ENNReal.toReal_rpow,ENNReal.toReal_ofNat,
    Real.eNorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _)] at hh
  exact hh

lemma Power.add (hX : Power P p X A) (hU : Power P p U B) (hxm : Measurable X)
    (hum : Measurable U) (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    Power P p (fun ω => X ω + U ω) (2 * (A+B)) := by
  have hi := (hX.integ.add hU.integ).const_mul 2
  have he := ae_of_all P fun ω => add_power_real (X ω) (U ω) hp hp₂
  have hm : Measurable (fun ω => |X ω + U ω|^p) := (hxm.add hum).norm.pow_const p
  refine ⟨hi.mono' hm.aestronglyMeasurable ?_,(integral_mono_of_nonneg
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hi he).trans ?_⟩
  · filter_upwards [he] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact h
  · simp only [Pi.add_apply,integral_const_mul,integral_add hX.integ hU.integ]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.bound hU.bound) (by norm_num)

lemma Power.const (P : Measure Ω) [IsProbabilityMeasure P] (x p : ℝ) :
    Power P p (fun _ => x) (|x|^p) :=
  ⟨integrable_const _,by simp⟩

lemma Power.scaleDown (hU : Power P p U (B * m ^ p)) (hm : 0 < m) :
    Power P p (fun ω => U ω / m) B := by
  have he (ω) : |U ω/m|^p = |U ω|^p / m^p := by
    rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le]
  constructor
  · simp_rw [he]
    exact hU.integ.div_const _
  · simp_rw [he]
    rw [integral_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hm p)).mpr hU.bound

lemma factors_pair (h : Factors F H C) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hX : Power P p X A) (hU : Power P p U B) (J : Ω → ℝ) :
    |∫ ω, U ω * (H (J ω + X ω) - H (J ω)) ∂P| ≤ 2*C*(A+B) := by
  have hn := h.nn
  have hi := (hX.integ.add hU.integ).const_mul (2*C)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans ?_)
  · filter_upwards with ω
    rw [abs_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_right (h.deriv_increment hp hp₂ _ _) (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (young _ _ hp) (by positivity)
  · simp only [Pi.add_apply,integral_const_mul,integral_add hX.integ hU.integ]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.bound hU.bound) (by positivity)

lemma factors_cross (h : Factors F H C) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hX : Power P p X A) (hU : Power P p U (B * m ^ p)) (hm : 0 < m) (J : Ω → ℝ) :
    |∫ ω, U ω * (H (J ω + X ω) - H (J ω)) ∂P| ≤ 2*C*(A+B)*m := by
  have hh := factors_pair h hp hp₂ hX (hU.scaleDown hm) J
  simp only [div_mul_eq_mul_div,integral_div,abs_div,abs_of_pos hm] at hh
  exact (div_le_iff₀ hm).mp hh

lemma factors_self (h : Factors F H C) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hX : Power P p X A) (J : Ω → ℝ) :
    |∫ ω, X ω * (F (J ω + X ω) - F (J ω)) ∂P| ≤ 2*C*A := by
  have hn := h.nn
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hX.integ.const_mul (2*C)) ?_).trans ?_)
  · filter_upwards with ω
    rw [abs_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_right (h.increment hp hp₂ _ _) (abs_nonneg _)).trans_eq ?_
    rw [mul_assoc,rpow_mul_one _ hp]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hX.bound (by positivity)

lemma factors_remainder (h : Factors F H C) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hU : Power P p U B) (V : Ω → ℝ) :
    |∫ ω, (F (V ω + U ω) - F (V ω) - U ω * H (V ω)) ∂P| ≤ 3*C*B := by
  have hn := h.nn
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hU.integ.const_mul (3*C))
      (ae_of_all _ fun _ => h.remainder hp hp₂ _ _)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hU.bound (by positivity)
end


section
variable {X U J : Ω → ℝ} {A B m d E L : ℝ} {F H : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
lemma product_int (hU : Integrable U P) (hX : Measurable X) (hF : Measurable F)
    (hB : ∀ x, |F x| ≤ C) : Integrable (fun ω => U ω * F (X ω)) P :=
  hU.mul_bdd (hF.comp hX).aestronglyMeasurable (ae_of_all _ fun _ => hB _)

omit [IsProbabilityMeasure P] in
lemma product_shift (hU : Integrable U P) (hX : Measurable X) (hJ : Measurable J)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω, U ω * F (J ω+X ω) ∂P) =
      (∫ ω, U ω * (F (J ω+X ω) - F (J ω)) ∂P) + ∫ ω, U ω * F (J ω) ∂P := by
  simp_rw [mul_sub]
  rw [integral_sub (product_int hU (show Measurable (fun ω => J ω + X ω) from hJ.add hX) hF hB) (product_int hU hJ hF hB),sub_add_cancel]

lemma exchange (h : Factors F H C) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hx : Measurable X) (hu : Measurable U) (hj : Measurable J) (hi : Integrable U P)
    (hX : Power P p X A) (hU : Power P p U (B*m^p)) (hm : 0 < m)
    (hD : Power P p (fun ω => d + U ω) L)
    (hE : |∫ ω, U ω * H (J ω) ∂P| ≤ E) :
    |(∫ ω, (F (J ω + X ω + (d + U ω)) - F (J ω + X ω)) ∂P) -
      d * (∫ ω, H (J ω + X ω) ∂P)| ≤ 3*C*L + (2*C*(A+B)*m + E) := by
  have h₁ := factors_remainder h hp hp₂ hD (fun ω => J ω + X ω)
  have h₂ := factors_cross h hp hp₂ hX hU hm J
  have hv : Measurable fun ω => J ω + X ω := hj.add hx
  have h₃ : Integrable (fun ω => F (J ω+X ω+(d+U ω))-F (J ω+X ω)) P :=
    (Stein.bounded_int (hv.add (hu.const_add d)) h.mf h.bf).sub (Stein.bounded_int hv h.mf h.bf)
  have hh : Integrable (fun ω => d * H (J ω+X ω)) P :=
    (Stein.bounded_int hv h.mh h.bh).const_mul _
  have hu' := product_int hi hv h.mh h.bh
  have h₄ := (abs_add_le _ _).trans (add_le_add h₂ hE)
  rw [← product_shift hi hx hj h.mh h.bh] at h₄
  simp only [add_mul d] at h₁
  have h₅ : Integrable (fun ω => d * H (J ω+X ω) + U ω * H (J ω+X ω)) P := hh.add hu'
  rw [integral_sub h₃ h₅,integral_add hh hu',integral_const_mul] at h₁
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ h₄))
  congr 1
  ring
end

end NonlinearEW.Sharp
