import NonlinearEW.CorrectionEnergyBase
import NonlinearEW.PositiveLogarithms
import NonlinearEW.PositiveDilation
import NonlinearEW.PositiveAuxiliary

/-!
# The normalized squared mark distribution

After weighting the Lévy measure by the squared normalized mark,
the logarithm of the remaining distance to the upper cutoff, scaled
by 2−α, has an exponential distribution multiplied by M^(2−α).
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange

lemma fromLog_meas (τ M : ℝ) : Measurable (fromLog τ M) := by unfold fromLog; fun_prop

include h₂ in
lemma log_size (hp : 0 < M) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, ENNReal.ofReal v * F v ∂sizes α (2-α) M) =
      ENNReal.ofReal (M ^ (2-α)) * ∫⁻ x, F (fromLog (2-α) M x) ∂marks := by
  have ht := sub_pos.mpr h₂
  have h := logarithmic_size h₂ (inv_pos.mpr ht).le hp
    (F:=F ∘ fromLog (2-α) M) (hF.comp (fromLog_meas _ _))
  rw [inv_mul_cancel₀ ht.ne',one_mul,show (2-α)⁻¹*(2-α)^2 = 2-α by field_simp] at h
  refine Eq.trans ?_ h
  rw [sizes_integral (by fun_prop),sizes_integral (by
    unfold fromLog Positive.vertical
    fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  simp only [comp_apply,fromLog_vertical ht hp hv.1]

include hα h₂ hM in
theorem log_mark {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (mark α 0 (ceiling α M) z ^ 2) *
        F (mark α 0 (ceiling α M) z) ∂levyMeasure α) =
      ENNReal.ofReal (M ^ (2-α)) * ∫⁻ x, F (fromLog (2-α) M x) ∂marks := by
  have hs := noiseScale_pos hα h₂
  have hp := zero_lt_one.trans_le hM
  have h := sizes_dilation (zero_lt_one.trans hα).le hs (ceiling α M)
    (F:=fun v => ENNReal.ofReal v * F v) (by fun_prop)
  rw [noiseScale_pow hα h₂,mul_div_cancel₀ _ (zero_lt_one.trans hα).ne',
    show noiseScale α * ceiling α M = M by
      rw [ceiling,Stein.cutoff,mul_left_comm,mul_inv_cancel₀ hs.ne',mul_one],
    log_size h₂ hp hF] at h
  refine Eq.trans ?_ h
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Ioc 0 (ceiling α M)
  · rw [mark,indicator_of_mem hz,weight,indicator_of_mem hz,
      ENNReal.ofReal_pow (mul_pos hs hz.1).le,sq,mul_assoc]
  simp only [mark,weight,indicator_of_notMem hz,zero_pow (by decide : (2:ℕ) ≠ 0),
    ENNReal.ofReal_zero,zero_mul]

include hα h₂ hM in
lemma log_atom {F : SpaceTime 2 → ℝ → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ z, ENNReal.ofReal (mark α 0 (ceiling α M) z.2.2 ^ 2) *
       F (z.1,z.2.1) (mark α 0 (ceiling α M) z.2.2) ∂intensity 2 α) =
      ENNReal.ofReal (M ^ (2-α)) *
        ∫⁻ q, ∫⁻ x, F q (fromLog (2-α) M x) ∂marks := by
  let e : SpaceTime 2 × ℝ ≃ᵐ Z := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (volume.prod (levyMeasure α)) (intensity 2 α) :=
    measurePreserving_prodAssoc _ _ _
  have hm := mark_meas α 0 (ceiling α M)
  have hi : Measurable (fun z : Z => ENNReal.ofReal (mark α 0 (ceiling α M) z.2.2 ^ 2) *
       F (z.1,z.2.1) (mark α 0 (ceiling α M) z.2.2)) :=
    (((hm.comp measurable_snd.snd).pow_const 2).ennreal_ofReal).mul
      (hF.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk (hm.comp measurable_snd.snd)))
  rw [← he.lintegral_comp hi]
  refine (lintegral_prod _ (hi.comp e.measurable).aemeasurable).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun q => log_mark hα h₂ hM
    (F:=F q) (hF.comp (measurable_const.prodMk measurable_id))

lemma marks_first : Integrable (fun x => x) marks ∧ ∫ x, x ∂marks = 1 := by
  have he : (∫⁻ x, ENNReal.ofReal x ∂marks) = 1 := by
    simpa [Real.Gamma_add_one (one_ne_zero : (1:ℝ) ≠ 0)] using marks_rpow (show (-1:ℝ) < 1 by norm_num)
  have hi : (∫ x, x ∂marks) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (marks_ae.mono fun _ h => h.le)
      measurable_id.aestronglyMeasurable, he,ENNReal.toReal_one]
  exact ⟨by_contra fun h => one_ne_zero (hi.symm.trans (integral_undef h)),hi⟩

end EnergyChange
end NonlinearEW.Sharp.Expansion
