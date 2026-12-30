import NonlinearEW.WeightedTail

/-!
## An exponent-uniform estimate for the predictable Poisson integral

We apply the same quadratic-linear function to the random integral and
its integrand before integrating over the scale. The two identical
improper integrals cancel. This avoids any factor diverging at p = 2.
-/

open MeasureTheory ProbabilityTheory StablePAM Set Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] {P : Measure Ω} [IsFiniteMeasure P]
    {μ : Measure (Atom X)} [SigmaFinite μ]
    {G : Atom X → Measure (Atom X) → ℝ}

open WeightedTail

private lemma low_high_cost {t : ℝ} (ht : 0<t) (u : Atom X) (m : Measure (Atom X)) :
    loCost t * ‖lowPart G (t/2) u m‖ₑ^(2:ℕ) + hiCost t * (2 * ‖highPart G (t/2) u m‖ₑ)
      = 4 * tailFun t |G u m| := by
  have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h4,h2]
  unfold lowPart highPart tailFun loCost hiCost
  split_ifs
  · simp only [eNorm_zero, mul_zero, add_zero, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · simp only [eNorm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add,
      Real.eNorm_eq_ofReal_abs]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring


theorem compInt_tailFun (hM : MeckeOn univ N P μ)
    (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hint : (∫⁻ ω, ∫⁻ u, ‖G u (N ω)‖ₑ ∂μ ∂P) ≠ ∞) {t : ℝ} (ht : 0<t) :
    (∫⁻ ω, tailFun t |compInt G μ (N ω)| ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ u, tailFun t |G u (N ω)| ∂μ ∂P := by
  let A := lowPart G (t/2)
  let B := highPart G (t/2)
  have hmA := measurable_lowPart hG (t/2)
  have hmB := measurable_highPart hG (t/2)
  have hab (u m) : |A u m| ≤ t / 2 := by
    dsimp [A, lowPart]; split_ifs with h
    · exact h
    · rw [abs_zero]; positivity
  have hae := ae_integrable_of_mecke hM hG (by simp) hp hint
  have hiA : (∫⁻ ω, ∫⁻ u, ‖A u (N ω)‖ₑ ∂μ ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hint (lintegral_mono fun ω => lintegral_mono fun u => ?_)
    dsimp [A, lowPart]; split_ifs <;> simp
  have hA := lintegral_compInt_sq_le_of_sigmaFinite hM hmA hab (by positivity)
    (isPredictableFun_lowPart hp _) hiA
  have hB := lintegral_compInt_le hM hmB (by simp) (isPredictableFun_highPart hp _)
  have ha : Measurable (fun ω => loCost t * ‖compInt A μ (N ω)‖ₑ^(2:ℕ)) :=
    measurable_const.mul ((measurable_compInt_kernel N hmA).eNorm.pow_const _)
  calc
    _ ≤ ∫⁻ ω, (loCost t * ‖compInt A μ (N ω)‖ₑ^(2:ℕ) +
           hiCost t * ‖compInt B μ (N ω)‖ₑ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hae] with ω hω
      rw [compInt_low_add_high hG (t/2) _ hω.1 hω.2]
      exact quadratic_linear ht _ _
    _ = loCost t * (∫⁻ ω, ‖compInt A μ (N ω)‖ₑ^(2:ℕ) ∂P) +
           hiCost t * (∫⁻ ω, ‖compInt B μ (N ω)‖ₑ ∂P) := by
      rw [lintegral_add_left ha, lintegral_const_mul' _ _ (by unfold loCost; finiteness),
        lintegral_const_mul' _ _ (by unfold hiCost; finiteness)]
    _ ≤ loCost t * (∫⁻ ω, ∫⁻ u, ‖A u (N ω)‖ₑ^(2:ℕ) ∂μ ∂P) +
           hiCost t * (2 * ∫⁻ ω, ∫⁻ u, ‖B u (N ω)‖ₑ ∂μ ∂P) :=
      add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB)
    _ = _ := by
      have hm : Measurable fun a : Ω × Atom X => ‖A a.2 (N a.1)‖ₑ^(2:ℕ) :=
        ((measurable_comp_kernel (N := N) hmA).comp measurable_swap).eNorm.pow_const _
      have ha0 : loCost t ≠ ∞ := ENNReal.ofReal_ne_top
      have hb0 : hiCost t ≠ ∞ := ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ ha0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ hb0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_add_left (show Measurable (fun ω => loCost t * (∫⁻ u, ‖A u (N ω)‖ₑ^(2:ℕ) ∂μ)) from
          measurable_const.mul (hm.lintegral_prod_right' (ν := μ)))]
      apply lintegral_congr
      intro ω
      rw [← lintegral_const_mul' _ _ ha0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ hb0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_add_left (show Measurable (fun u => loCost t * ‖A u (N ω)‖ₑ^(2:ℕ)) from
          measurable_const.mul (hm.comp (measurable_const.prodMk measurable_id)))]
      exact lintegral_congr fun u => low_high_cost ht u _


/-- The moment constant is 4 for *all* 1 < p < 2. In particular it stays
bounded as p increases to the planar endpoint. -/
theorem compInt_uniform (hM : MeckeOn univ N P μ)
    (hG : Measurable (uncurry G)) (hp : IsPredictableFun G)
    (hint : (∫⁻ ω, ∫⁻ u, ‖G u (N ω)‖ₑ ∂μ ∂P) ≠ ∞) {p : ℝ} (hp1 : 1<p) (hp2 : p<2) :
    (∫⁻ ω, ‖compInt G μ (N ω)‖ₑ^p ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ u, ‖G u (N ω)‖ₑ^p ∂μ ∂P := by
  have hJ : Measurable fun ω => compInt G μ (N ω) := measurable_compInt_kernel N hG
  let H := fun a : Ω × Atom X => G a.2 (N a.1)
  have hH : Measurable H := (measurable_comp_kernel (N := N) hG).comp measurable_swap
  rw [← lintegral_prod _ (hH.eNorm.pow_const p).aemeasurable]
  apply WeightedTail.moment hp1 hp2 hJ.aemeasurable hH
  intro t ht'
  have hme : Measurable (fun a => tailFun t |H a|) :=
    measurable_tailFun.comp (measurable_const.prodMk (continuous_abs.measurable.comp hH))
  rw [lintegral_prod _ hme.aemeasurable]
  exact compInt_tailFun hM hG hp hint ht'

end NonlinearEW
