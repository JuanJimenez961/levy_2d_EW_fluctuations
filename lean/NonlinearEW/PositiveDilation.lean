import NonlinearEW.PositiveRowProduct
import NonlinearEW.OrderedHeat
import StablePAM.Comparison.ComparisonMarks

/-! # Passage from the original Lévy intensity to physical jump sizes -/
open MeasureTheory StablePAM Set Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem weight_composed {β : ℝ} (hβ : 0 < β) (L z : ℝ) :
    weight β 0 L z = (Ioc 0 (β*L)).indicator ENNReal.ofReal (β*z) := by
  have h : β*z ∈ Set.Ioc 0 (β*L) ↔ z ∈ Set.Ioc 0 L := by
    rw [Set.mem_Ioc,Set.mem_Ioc,mul_le_mul_iff_right₀ hβ,mul_pos_iff_of_pos_left hβ]
  simp only [weight,Set.indicator,h]

theorem sizes_dilation {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β)
    (L : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, weight β 0 L z * F (β*z) ∂levyMeasure α) =
      ∫⁻ v, F v ∂sizes α (α * β ^ α) (β*L) := by
  let M := β*L
  let H (v : ℝ) := ENNReal.ofReal v * F v
  have hH : Measurable H := by unfold H; fun_prop
  have he : (fun z => weight β 0 L z * F (β*z)) =
      fun z => (Ioc 0 M).indicator H (β*z) := by
    funext z
    rw [weight_composed hβ]
    exact (Set.indicator_mul_left _ _ _).symm
  rw [he,← lintegral_map (hH.indicator measurableSet_Ioc)
    (show Measurable (fun z => β*z) by fun_prop),map_mul_levyMeasure ha hβ,lintegral_smul_measure,
    smul_eq_mul,lintegral_indicator measurableSet_Ioc,levyMeasure,
    restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hH,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,sizes_integral hF]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hv' := hv.1
  unfold H
  rw [Pi.mul_apply,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have hp : v ^ (-1-α) * v = v ^ (-α) := by
    have h := Real.rpow_add hv' (-1-α) 1
    rw [Real.rpow_one,show -1-α+1 = -α by ring] at h
    exact h.symm
  rw [mul_assoc _ _ v,mul_assoc _ _ v,hp]
  congr 2
  ring

theorem sizes_dilation_row {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β)
    (L : ℝ) (n : ℕ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, (∏ i ∈ range n, weight β 0 L (z i)) * F (fun i => β*z i)
      ∂rowLaw (levyMeasure α) n) =
      ∫⁻ v, F v ∂rowLaw (sizes α (α * β ^ α) (β*L)) n :=
  row_weight_map (measurable_weight _ _ _) (measurable_const.mul measurable_id) (mul_zero _)
    (fun _ => sizes_dilation ha hβ L) n hF

theorem weight_mono_lower {b : ℝ} (hb : 0 ≤ b) (β L z : ℝ) :
    weight β b L z ≤ weight β 0 L z :=
  Set.indicator_le_indicator_of_subset (Set.Ioc_subset_Ioc_left hb) (fun _ => bot_le) _

end NonlinearEW.Positive
