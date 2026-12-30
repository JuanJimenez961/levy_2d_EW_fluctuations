import StablePAM.Noise.CompensatedSecondMoment

/-!
## An exponent-uniform estimate for the predictable Poisson integral

We apply the same quadratic-linear function to the random integral and
its integrand before integrating over the scale. The two identical
improper integrals cancel. This avoids any factor diverging at p = 2.
-/

open MeasureTheory ProbabilityTheory StablePAM Set Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.WeightedTail

def loCost (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (16 / t ^ 2)
def hiCost (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (8 / t)

lemma quadratic_linear {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    tailFun t |x+y| ≤ loCost t * ‖x‖ₑ ^ (2:ℕ) + hiCost t * ‖y‖ₑ := by
  rw [loCost, hiCost, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold tailFun
  have h := abs_add_le x y
  split_ifs with he
  · apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [sq_nonneg (|x+y| - |x|), mul_le_mul_of_nonneg_right h (abs_nonneg (x+y)),
      mul_le_mul_of_nonneg_right he (abs_nonneg y), mul_nonneg ht.le (abs_nonneg y)]
  · apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [sq_nonneg (4 * |x|-t), mul_le_mul_of_nonneg_right h ht.le,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge he)) ht.le]

def coeff (p : ℝ) := ENNReal.ofReal (2^p/(2-p) + 2^(p+1)/(p-1))

lemma integrate_tail {E : Type*} [MeasurableSpace E] {Q : Measure E} [SFinite Q]
    {g : E → ℝ} (hg : Measurable g) {p : ℝ} (hp : 1<p) (hp2 : p<2) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ x, tailFun t |g x| ∂Q) * ENNReal.ofReal (t^(p-1))) =
       coeff p * ∫⁻ x, ‖g x‖ₑ^p ∂Q := by
  have hm : Measurable fun u : ℝ × E =>
      tailFun u.1 |g u.2| * ENNReal.ofReal (u.1^(p-1)) :=
    (measurable_tailFun.comp (measurable_fst.prodMk (continuous_abs.measurable.comp (hg.comp measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
  simp_rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul' _ _ (show coeff p ≠ ∞
    from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  have hpm : 0<p-1 := by linarith
  have hp0 : 0<p := by linarith
  dsimp only [coeff]
  rw [lintegral_tailFun hp hp2 (abs_nonneg _), ENNReal.ofReal_mul (by positivity),
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]




/-- Integrating the same quadratic-linear function on both sides cancels
the scalar factor, including its singularity at the endpoints. -/
theorem moment {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [SFinite P] {Q : Measure E} [SFinite Q]
    {X : Ω → ℝ} {Y : E → ℝ} {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hX : AEMeasurable X P) (hY : Measurable Y)
    (ht : ∀ t : ℝ, 0<t → (∫⁻ ω, tailFun t |X ω| ∂P) ≤
      4 * ∫⁻ a, tailFun t |Y a| ∂Q) :
    (∫⁻ ω, ‖X ω‖ₑ^p ∂P) ≤ 4 * ∫⁻ a, ‖Y a‖ₑ^p ∂Q := by
  have cp : coeff p ≠ 0 := by
    unfold coeff
    have h₁ : 0<p-1 := by linarith
    have h₂ : 0<2-p := by linarith
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have he (f : ℝ → ℝ≥0∞) :
      (∫⁻ ω, f (X ω) ∂P) = ∫⁻ ω, f (hX.mk X ω) ∂P :=
    lintegral_congr_ae (hX.ae_eq_mk.mono (fun _ h => congrArg f h))
  rw [he (fun x => ‖x‖ₑ^p)]
  apply (ENNReal.mul_le_mul_iff_right cp (show coeff p ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  rw [mul_left_comm (coeff p) (4:ℝ≥0∞), ← integrate_tail hX.measurable_mk hp1 hp2,
    ← integrate_tail hY hp1 hp2, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht'
  rw [← mul_assoc, ← he (fun x => tailFun t |x|)]
  exact mul_le_mul' (ht t ht') le_rfl

end NonlinearEW.WeightedTail
