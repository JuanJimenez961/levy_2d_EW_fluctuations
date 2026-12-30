import NonlinearEW.WeightedTail
import LevyIntegration.PowerIntegral

/-!
# A uniform constant for a compensated Lévy integral

This file works with the marked predictable sigma-field of LevyIntegration.
It uses the library's isometry and existence theorem. The scale integration
is shared with the separate Mecke proof in UniformPoisson.
-/
open MeasureTheory Filter Set LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Marked
open WeightedTail

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Noise d P} {R : MarkField d Ω} {p : ℝ}

private def small (t x : ℝ) := if |x| ≤ t/2 then x else 0
private def large (t x : ℝ) := if |x| ≤ t/2 then 0 else x

private theorem split_cost {t : ℝ} (ht : 0 < t) (x : ℝ) :
    loCost t * ‖small t x‖ₑ^(2:ℝ) + hiCost t * (2 * ‖large t x‖ₑ) =
      4 * StablePAM.tailFun t |x| := by
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.rpow_two]
  unfold small large StablePAM.tailFun loCost hiCost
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

private theorem tail (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (t : ℝ) (ht : 0 < t) :
    (∫⁻ ω, StablePAM.tailFun t |ξ.centered R ω| ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ a, StablePAM.tailFun t |R ω a| ∂ξ.intensity ∂P := by
  let A : MarkField d Ω := fun ω a => small t (R ω a)
  let B : MarkField d Ω := fun ω a => large t (R ω a)
  have hA : ξ.RealPredictable A := hR.realtest (f:=small t)
    (Measurable.ite (measurableSet_le (continuous_abs.measurable : Measurable fun x : ℝ => |x|) measurable_const) measurable_id measurable_const)
  have hB : ξ.RealPredictable B := hR.realtest (f:=large t)
    (Measurable.ite (measurableSet_le (continuous_abs.measurable : Measurable fun x : ℝ => |x|) measurable_const) measurable_const measurable_id)
  have ha : (∫⁻ ω, ∫⁻ a, ‖A ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono fun _ => lintegral_mono fun _ => ?_)
    dsimp [A, small]; split_ifs <;> simp
  have hb : (∫⁻ ω, ∫⁻ a, ‖B ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono fun _ => lintegral_mono fun _ => ?_)
    dsimp [B, large]; split_ifs <;> simp
  have hsplit : ξ.centered R =ᵐ[P] ξ.centered A + ξ.centered B := by
    filter_upwards [hA.integrable_sample ha, hB.integrable_sample hb,
      hA.integrable_path ha, hB.integrable_path hb] with ω a b c d'
    have he : R ω = fun z => A ω z + B ω z := by
      funext z
      dsimp [A,B,small,large]; split_ifs <;> simp
    rw [Pi.add_apply, Noise.centered, he, integral_add a b, integral_add c d']
    unfold Noise.centered
    ring
  have h0 : loCost t ≠ ∞ := ENNReal.ofReal_ne_top
  have h1 : hiCost t ≠ ∞ := ENNReal.ofReal_ne_top
  have hm : Measurable (fun u : Ω × Mark d => ‖A u.1 u.2‖ₑ^(2:ℝ)) :=
    hA.measurable.eNorm.pow_const _
  calc
    _ ≤ ∫⁻ ω, (loCost t * ‖ξ.centered A ω‖ₑ^(2:ℝ) +
        hiCost t * ‖ξ.centered B ω‖ₑ) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hsplit] with ω he
      rw [he, Pi.add_apply, ENNReal.rpow_two]
      exact quadratic_linear ht _ _
    _ ≤ loCost t * (∫⁻ ω, ∫⁻ a, ‖A ω a‖ₑ^(2:ℝ) ∂ξ.intensity ∂P) +
        hiCost t * (2 * ∫⁻ ω, ∫⁻ a, ‖B ω a‖ₑ ∂ξ.intensity ∂P) := by
      rw [lintegral_add_left' (show AEMeasurable (fun ω => loCost t * ‖ξ.centered A ω‖ₑ^(2:ℝ)) P
        from aemeasurable_const.mul ((ξ.centered_aemeasurable hA ha).eNorm.pow_const _)),
        lintegral_const_mul' _ _ h0, lintegral_const_mul' _ _ h1]
      exact add_le_add (mul_le_mul' le_rfl (ξ.isometry hA ha))
        (mul_le_mul' le_rfl (ξ.centered_first hB))
    _ = _ := by
      rw [← lintegral_const_mul' _ _ h0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ h1, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_add_left (show Measurable (fun ω => loCost t *
          (∫⁻ a, ‖A ω a‖ₑ^(2:ℝ) ∂ξ.intensity)) from
            measurable_const.mul (hm.lintegral_prod_right' (ν:=ξ.intensity)))]
      apply lintegral_congr
      intro ω
      rw [← lintegral_const_mul' _ _ h0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_const_mul' _ _ h1, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        ← lintegral_add_left (show Measurable (fun a => loCost t * ‖A ω a‖ₑ^(2:ℝ)) from
            measurable_const.mul ((hA.path ω).eNorm.pow_const _))]
      exact lintegral_congr fun z => split_cost ht (R ω z)

theorem centered_bound (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖ξ.centered R ω‖ₑ^p ∂P) ≤
      4 * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ^p ∂ξ.intensity ∂P := by
  let _ := ξ.isProbability
  have hY : Measurable (fun z : Ω × Mark d => R z.1 z.2) := hR.measurable
  rw [← lintegral_prod _ (hY.eNorm.pow_const p).aemeasurable]
  apply WeightedTail.moment hp hp2 (ξ.centered_aemeasurable hR hf) hR.measurable
  intro t ht
  have hm : Measurable (fun a => StablePAM.tailFun t |Function.uncurry R a|) :=
    StablePAM.measurable_tailFun.comp
      (measurable_const.prodMk (continuous_abs.measurable.comp hR.measurable))
  rw [lintegral_prod _ hm.aemeasurable]
  exact tail hR hf t ht

/-- Existence by retained amplitudes and the uniform p-moment estimate.
No absolute first moment of the integrand is assumed. -/
theorem compensated_power_four (hR : ξ.RealPredictable R)
    (hf : (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    ∃ I : Ω → ℝ, AEMeasurable I P ∧
      TendstoInMeasure P (fun j => ξ.centered (retain R j)) atTop I ∧
      (∫⁻ ω, ‖I ω‖ₑ ^ p ∂P) ≤ 4 * ∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ^ p ∂ξ.intensity ∂P := by
  obtain ⟨_, h⟩ := ξ.compensated_power hp.le hp2.le
  obtain ⟨I, hm, ht, _⟩ := h hR hf
  refine ⟨I, hm, ht, ?_⟩
  obtain ⟨φ, _, hlim⟩ := ht.exists_seq_tendsto_ae
  let Y := fun j ω => ‖ξ.centered (retain R (φ j)) ω‖ₑ ^ p
  have hY (j : ℕ) : AEMeasurable (Y j) P :=
    (ξ.centered_aemeasurable (hR.truncate (φ j))
      (retain_first_finite hp.le (φ j) hf)).eNorm.pow_const p
  calc
    _ = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact (hω.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Y j ω ∂P) atTop := lintegral_liminf_le' hY
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall fun j =>
      (centered_bound (hR.truncate (φ j)) (retain_first_finite hp.le (φ j) hf) hp hp2).trans
        (mul_le_mul' le_rfl (retain_power_le (zero_lt_one.trans hp) (φ j) ξ R))).frequently

end NonlinearEW.Marked
