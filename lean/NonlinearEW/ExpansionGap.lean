import NonlinearEW.ExpansionKernel

/-! The contribution from time gaps shorter than a mark-dependent duration. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ}

def lost (α β a b δ : ℝ) (z y : Z) := K D α β a b z y - kept D α β a b δ z y

lemma lost_meas (α β a b δ : ℝ) : Measurable (uncurry (lost D α β a b δ)) :=
  (K_meas D α β a b).sub (kept_meas D α β a b δ)

lemma heat_interval (T l : ℝ) (x : Space 2) :
    (∫⁻ v : SpaceTime 2, (Ioo (T-l) T).indicator
      (fun s => heat (T-s) x v.2) v.1) = ENNReal.ofReal l := by
  let f := fun v : SpaceTime 2 => (Ioo (T-l) T).indicator
      (fun s => heat (T-s) x v.2) v.1
  have hm : Measurable f := by
    have h : Measurable (fun v : SpaceTime 2 => heat (T-v.1) x v.2) :=
      measurable_heat_comp (by fun_prop) measurable_const measurable_snd
    exact Measurable.ite (measurable_fst measurableSet_Ioo) h measurable_const
  change (∫⁻ v, f v ∂(volume.prod volume)) = _
  rw [lintegral_prod _ hm.aemeasurable]
  have hs (s : ℝ) : (∫⁻ y, f (s,y)) = (Ioo (T-l) T).indicator (fun _ => (1:ℝ≥0∞)) s := by
    by_cases h : s ∈ Ioo (T-l) T
    · simp only [f,indicator_of_mem h]
      exact isTransitionDensity_heat.lintegral_eq_one _ _ (sub_pos.mpr h.2)
    · simp [f,h]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,one_mul,Real.volume_Ioo,
    sub_sub_cancel]

lemma lost_interval (α β a b δ : ℝ) (z : Z) (w : ℝ) :
    (∫⁻ v : SpaceTime 2, ‖lost D α β a b δ z (v.1,v.2,w)‖ₑ) ≤
      ‖q D α a b z‖ₑ * weight β a b w * ENNReal.ofReal (delay α β a b δ z.2.2 w) := by
  let l := delay α β a b δ z.2.2 w
  rw [← heat_interval z.1 l z.2.1,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top eNorm_ne_top (by unfold weight Set.indicator; split_ifs <;> finiteness))]
  apply lintegral_mono
  rintro ⟨s,x⟩
  dsimp only [lost,kept]
  by_cases hh : delay α β a b δ z.2.2 w ≤ z.1-s
  · simp [hh]
  by_cases hs : 0 < s ∧ s < z.1
  · have hm : s ∈ Ioo (z.1-l) z.1 := ⟨by unfold l;linarith, hs.2⟩
    simp only [hh,ite_false,sub_zero,K,link,hs,and_self,ite_true,indicator_of_mem hm,
      eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  · simp [K,link,hs,hh]


include hα h₂ hβ ha hM hlim in
lemma lost_row (hδ : 0 < δ) (z : Z) :
    (∫⁻ y, ‖lost D α β a b δ z y‖ₑ ∂intensity 2 α) ≤
      ENNReal.ofReal (fluctScale α β ^ 2/δ*M) *
      ENNReal.ofReal (|q D α a b z| * mark α a b z.2.2) := by
  let e : SpaceTime 2 × ℝ ≃ᵐ Z := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (volume.prod (levyMeasure α)) (intensity 2 α) :=
    measurePreserving_prodAssoc _ _ _
  have hm := ((lost_meas D α β a b δ).comp
    ((measurable_const (a:=z)).prodMk measurable_id)).eNorm
  change Measurable (fun y => ‖lost D α β a b δ z y‖ₑ) at hm
  have hs := fluctScale_pos hα h₂ hβ
  have hz := mark_nn hα h₂ ha.le b z.2.2
  let c := ‖q D α a b z‖ₑ * ENNReal.ofReal (fluctScale α β * mark α a b z.2.2 / δ)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top
  rw [← he.lintegral_comp hm, lintegral_prod_symm' _ (show Measurable
    (fun u : SpaceTime 2 × ℝ => ‖lost D α β a b δ z (e u)‖ₑ) from hm.comp e.measurable)]
  refine le_trans (b:=∫⁻ w, c * (weight β a b w * weight (noiseScale α) a b w)
    ∂levyMeasure α) ?_ ?_
  · apply lintegral_mono
    intro w
    have hw := mark_nn hα h₂ ha.le b w
    refine (lost_interval D α β a b δ z w).trans_eq ?_
    dsimp only [delay,c]
    rw [mul_div_right_comm,ENNReal.ofReal_mul (by positivity),
      ← mark_enorm hα h₂ ha.le,Real.eNorm_eq_ofReal hw]
    ring
  · rw [lintegral_const_mul' _ _ hc]
    refine (mul_le_mul' le_rfl (mark_budget hα h₂ hβ ha.le hM hlim)).trans_eq ?_
    unfold c
    have hm₀ := zero_le_one.trans hM
    rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring


include hα h₂ hβ ha hM hlim in
lemma lost_energy (hδ : 0 < δ) :
    (∫⁻ z, ∫⁻ y, ‖lost D α β a b δ z y‖ₑ ∂intensity 2 α ∂intensity 2 α) ≤
      ENNReal.ofReal (phiMass D * M ^ 2 * (fluctScale α β ^ 2 / δ)) := by
  refine (lintegral_mono (lost_row D hα h₂ hβ ha hM hlim hδ)).trans ?_
  have hm := zero_le_one.trans hM
  have h := q_mark_one D hα h₂ ha.le hM hlim
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ (fun z =>
      mul_nonneg (abs_nonneg _) (mark_nn hα h₂ ha.le b z.2.2))),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ fluctScale α β ^ 2 / δ * M by positivity)).trans_eq
    (by ring)

end NonlinearEW.Sharp.Expansion
