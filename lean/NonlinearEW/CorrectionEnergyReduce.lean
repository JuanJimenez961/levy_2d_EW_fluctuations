import NonlinearEW.CorrectionEnergyHeat

/-!
# Disintegration of both energies

Use the normalized squared mark law twice. The resulting integrals
are with respect to one fixed measure independent of all couplings.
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

def amount (α β M : ℝ) (k : Bool) := if k then weightedMass D α β M else keptMass D α β M

def pairValue (α β M : ℝ) (k : Bool) (p : Z × Z) :=
  multiplier k (mark α 0 (ceiling α M) p.1.2.2) (mark α 0 (ceiling α M) p.2.2.2) *
    (kept D α β 0 (ceiling α M) (gap α) p.1 p.2)^2

include hα h₂ hβ hM in
theorem amount_eq (k : Bool) :
    amount D α β M k = (∫⁻ z, ∫⁻ y, ENNReal.ofReal (pairValue D α β M k (z,y))
      ∂intensity 2 α ∂intensity 2 α).toReal := by
  have hi : Integrable (pairValue D α β M k) ((intensity 2 α).prod (intensity 2 α)) := by
    cases k
    · unfold pairValue
      simpa only [multiplier,Bool.false_eq_true,ite_false,one_mul] using
        keptMass_integrable D hα h₂ hβ hM
    exact weightedMass_integrable D hα h₂ hβ hM
  have h := integral_prod (pairValue D α β M k) hi
  rw [integral_eq_lintegral_of_nonneg_ae (f:=pairValue D α β M k) (ae_of_all _ fun p => mul_nonneg
    (multiplier_nn k (mark_nn hα h₂ le_rfl _ _) (mark_nn hα h₂ le_rfl _ _)) (sq_nonneg _))
    hi.aestronglyMeasurable,lintegral_prod _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at h
  refine Eq.trans ?_ h.symm
  cases k <;> simp [pairValue,multiplier,amount,weightedMass,keptMass]

def residual (α β M : ℝ) (k : Bool) (q : SpaceTime 2) (u : ℝ) :=
  ∫⁻ y, ENNReal.ofReal (mark α 0 (ceiling α M) y.2.2 ^ 2) *
    body D α β k q u (mark α 0 (ceiling α M) y.2.2) (y.1,y.2.1) ∂intensity 2 α

lemma residual_meas (α β M : ℝ) (k : Bool) :
    Measurable (uncurry (residual D α β M k)) := by
  have hm := mark_meas α 0 (ceiling α M)
  unfold residual uncurry
  refine Measurable.lintegral_prod_right ?_
  exact (((hm.comp measurable_snd.snd.snd).pow_const 2).ennreal_ofReal).mul
    (body_meas D α β k measurable_fst.fst measurable_fst.snd
      (hm.comp measurable_snd.snd.snd) (measurable_snd.fst.prodMk measurable_snd.snd.fst))

include hα h₂ hM in
lemma residual_eq (k : Bool) (β : ℝ) (q : SpaceTime 2) (u : ℝ) :
    residual D α β M k q u =
      ENNReal.ofReal (M^(2-α)) *
      ∫⁻ y, ∫⁻ r, body D α β k q u (fromLog (2-α) M y) r ∂volume ∂marks := by
  have hm : Measurable (uncurry fun r v => body D α β k q u v r) :=
    body_meas D _ _ _ measurable_const measurable_const measurable_snd measurable_fst
  rw [residual,log_atom hα h₂ hM hm]
  congr 1
  exact lintegral_lintegral_swap
    (body_meas D _ _ _ measurable_const measurable_const
      ((fromLog_meas _ _).comp measurable_snd) measurable_fst).aemeasurable

include hα h₂ hβ hM in
lemma amount_nested (k : Bool) :
    amount D α β M k =
      (ENNReal.ofReal (M^(2-α)) ^ 2 *
        ∫⁻ q, ∫⁻ x, ∫⁻ y, ∫⁻ r, body D α β k q (fromLog (2-α) M x)
          (fromLog (2-α) M y) r ∂volume ∂marks ∂marks ∂volume).toReal := by
  rw [amount_eq D hα h₂ hβ hM]
  congr 1
  have hi (z : Z) :
      (∫⁻ y, ENNReal.ofReal (pairValue D α β M k (z,y)) ∂intensity 2 α) =
      ENNReal.ofReal (mark α 0 (ceiling α M) z.2.2 ^ 2) *
        residual D α β M k (z.1,z.2.1) (mark α 0 (ceiling α M) z.2.2) := by
    rw [residual,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y => kernel_eq D hα h₂ hβ k _ z y
  simp_rw [hi]
  rw [log_atom hα h₂ hM (residual_meas D α β M k)]
  simp_rw [residual_eq D hα h₂ hM,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [sq,mul_assoc]

end EnergyChange
end NonlinearEW.Sharp.Expansion
