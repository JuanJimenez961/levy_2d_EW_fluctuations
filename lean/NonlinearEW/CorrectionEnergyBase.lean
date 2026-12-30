import NonlinearEW.ExpansionCharacteristic

/-!
# Deterministic integrals of the retained second-order kernel

The atoms are in the original coordinates. The first atom is the later
one. No lower cutoff is used, even in the integrability statements.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)

def keptMass (α β M : ℝ) :=
  ∫ z, ∫ y, (kept D α β 0 (ceiling α M) (gap α) z y)^2 ∂intensity 2 α ∂intensity 2 α

def weightedMass (α β M : ℝ) :=
  ∫ z, ∫ y, (mark α 0 (ceiling α M) z.2.2 + mark α 0 (ceiling α M) y.2.2) *
    (kept D α β 0 (ceiling α M) (gap α) z y)^2 ∂intensity 2 α ∂intensity 2 α

include hα h₂ hM in
lemma probe_finite :
    (∫⁻ z, ‖q D α 0 (ceiling α M) z‖ₑ ^ mid α ∂intensity 2 α) ≠ ∞ := by
  have hp := hα.trans (mid_left h₂)
  have hp' := mid_right h₂
  have h₀ := zero_le_one.trans hM
  have hD := bound_nn D
  have hA : 1 ≤ 1+D.bound := le_add_of_nonneg_right hD
  have ht := sub_pos.mpr hp
  have hi := (q_mark D hα h₂ (a:=0) (b:=ceiling α M) le_rfl h₀ le_rfl ht (by simpa using mid_left h₂)).1
  have hh := (hi.const_mul (1+D.bound)).hasFiniteIntegral
  refine ne_top_of_le_ne_top (hasFiniteIntegral_iff_eNorm.mp hh).ne ?_
  apply lintegral_mono
  intro z
  have hz := mark_nn hα h₂ (a:=0) le_rfl (ceiling α M) z.2.2
  have hw := abs_nonneg (q D α 0 (ceiling α M) z)
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg hw (zero_lt_one.trans hp).le,
    Real.eNorm_eq_ofReal (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hq : |q D α 0 (ceiling α M) z|^(mid α-1) ≤
      (1+D.bound)*mark α 0 (ceiling α M) z.2.2^(mid α-1) := by
    refine (Real.rpow_le_rpow hw ((q_bound D hα h₂ le_rfl (ceiling α M) z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hz)) ht.le).trans ?_
    rw [Real.mul_rpow (by positivity) hz]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hA (by linarith)) (by positivity)
  have he := Real.rpow_add_of_nonneg hw ht.le zero_le_one
  rw [sub_add_cancel,Real.rpow_one] at he
  rw [he]
  exact (mul_le_mul_of_nonneg_right hq hw).trans_eq (by ring)

include hα h₂ hβ hM in
theorem keptMass_energy :
    pairEnergy α (kept D α β 0 (ceiling α M) (gap α)) ≠ ∞ := by
  have hp := mid_left h₂
  have hp' := mid_right h₂
  have h₀ := zero_lt_one.trans (hα.trans hp)
  let C := ENNReal.ofReal (α * β ^ mid α * (ceiling α M)^(mid α - α) / (mid α-α)) *
    ENNReal.ofReal (heatChaosHp 2 (mid α) * D.t^(2-mid α)/(2-mid α))
  have hC : C ≠ ∞ := by unfold C; finiteness
  have hx (z : Z) : (∫⁻ y, ‖K D α β 0 (ceiling α M) z y‖ₑ ^ mid α ∂intensity 2 α) ≤
      ‖q D α 0 (ceiling α M) z‖ₑ ^ mid α * C := by
    by_cases hz : z.1 ∈ Ioo 0 D.t
    · simp only [K,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.mul_rpow_of_nonneg _ _ h₀.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h₀.le eNorm_ne_top)]
      refine mul_le_mul' le_rfl ?_
      refine (lintegral_mono fun y =>
        ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le h₀.le).trans ?_
      rw [link_power (measurable_weight _ _ _) _ _ hz.1.le h₀ hp']
      exact mul_le_mul' (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ.le le_rfl hp)
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1.le hz.2.le (sub_pos.mpr hp').le)
            (heatChaosHp_pos h₀).le) (sub_pos.mpr hp').le))
    have hq : q D α 0 (ceiling α M) z = 0 := by simp [q,Stein.product,Flat.Probe.phi,hz]
    simp [K,hq,ENNReal.zero_rpow_of_pos h₀]
  rw [pairEnergy,energy,lintegral_prod _ ((kept_meas D ..).eNorm.pow_const 2).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z => lintegral_mono
    (kept_square D hα h₂ hβ (gap_pos h₂) (gap_bound hα h₂).1 le_rfl (ceiling α M) z))
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ne_top_of_le_ne_top ?_ (mul_le_mul' le_rfl (lintegral_mono hx))
  rw [lintegral_mul_const' _ _ hC]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (probe_finite D hα h₂ hM) hC)

include hα h₂ hβ hM

theorem keptMass_integrable :
    Integrable (fun p : Z × Z => (kept D α β 0 (ceiling α M) (gap α) p.1 p.2)^2)
      ((intensity 2 α).prod (intensity 2 α)) :=
  (energy_mem (kept_meas D ..) (keptMass_energy D hα h₂ hβ hM)).integrable_sq

theorem weightedMass_integrable :
    Integrable (fun p : Z × Z =>
      (mark α 0 (ceiling α M) p.1.2.2 + mark α 0 (ceiling α M) p.2.2.2) *
        (kept D α β 0 (ceiling α M) (gap α) p.1 p.2)^2)
      ((intensity 2 α).prod (intensity 2 α)) := by
  have hm := mark_meas α 0 (ceiling α M)
  refine ((keptMass_integrable D hα h₂ hβ hM).const_mul (M+M)).mono'
    ((((hm.comp measurable_fst.snd.snd).add (hm.comp measurable_snd.snd.snd)).mul
      ((kept_meas D ..).pow_const 2)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  have h := mark_nn hα h₂ (a:=0) le_rfl (ceiling α M)
  have he := mark_le hα h₂ (zero_le_one.trans hM) le_rfl 0
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (h _) (h _)) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (add_le_add (he _) (he _)) (sq_nonneg _)

end NonlinearEW.Sharp.Expansion
