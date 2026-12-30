import NonlinearEW.SharpSecondSides

/-!
# Moment estimates for the past and future parts of one insertion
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

lemma link_meas {w : ℝ → ℝ≥0∞} (hw : Measurable w) (r : SpaceTime 2) :
    Measurable (link heat w 0 r) :=
  (measurable_link heat w 0 measurable_heat hw).comp (measurable_const.prodMk measurable_id)

lemma link_power {w : ℝ → ℝ≥0∞} (hw : Measurable w) (α : ℝ) (r : SpaceTime 2)
    (hr : 0 ≤ r.1) (hp : 0 < p) (hp₂ : p < 2) :
    (∫⁻ y, link heat w 0 r y ^ p ∂intensity 2 α) =
      (∫⁻ z, w z ^ p ∂levyMeasure α) *
        ENNReal.ofReal (heatChaosHp 2 p * r.1^(2-p)/(2-p)) := by
  let G := fun u : SpaceTime 2 => heat (r.1-u.1) r.2 u.2 ^ p
  have hm : Measurable G := (measurable_heat_comp (f:=fun u : SpaceTime 2 => r.1-u.1)
    (g:=fun _ => r.2) (h:=Prod.snd) (by fun_prop) measurable_const measurable_snd).pow_const p
  have h := lintegral_intensity (lam:=volume) (ν:=levyMeasure α) _ 0 (hw.pow_const p) hm r.1
  have he : heatChaosGamma 2 p = 2-p := by unfold heatChaosGamma; push_cast; ring
  simp only [G] at h
  rw [lintegral_heat_pow_flat hp (by rw [he]; exact sub_pos.mpr hp₂) hr,he] at h
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro y
  simp only [link]
  split_ifs
  · exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
  · exact ENNReal.zero_rpow_of_pos hp

lemma link_budget (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hmax : b ≤ cutHeight β) (hp : α < p) (hp₂ : p < 2) (r : SpaceTime 2)
    (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    4 * (∫⁻ y, link heat (weight β a b) 0 r y ^ p ∂intensity 2 α) ≤
      ENNReal.ofReal (cost α β p T) := by
  have hα₀ := zero_lt_one.trans hα
  have hp₀ := hα₀.trans hp
  have h₀ := sub_pos.mpr hp₂
  rw [link_power (measurable_weight _ _ _) _ _ hr hp₀ hp₂,cost,
    ENNReal.ofReal_mul (by positivity [height_pos β,sub_pos.mpr hp]),
    ENNReal.ofReal_mul (by norm_num),show ENNReal.ofReal 4 = 4 by norm_num,mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ ?_)
  · refine (lintegral_weight_rpow_le hα₀.le hβ ha.le hp).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hp).le))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.le.trans hb) hmax
      (sub_pos.mpr hp).le) (by positivity)
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr ht h₀.le)
        (heatChaosHp_pos hp₀).le) h₀.le)

variable {D} {g : Z → ℝ} {z : Z}

namespace Side

lemma integ (h : Side D α β a b z g) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hm : Measurable g) :
    Integrable g (intensity 2 α) := by
  rcases h with ⟨τ,r,hτ,_,_,hs⟩
  refine ⟨hm.aestronglyMeasurable,(lintegral_mono hs).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hτ.lintegral_comp (link_meas (measurable_weight _ _ _) _),
    link_mass (measurable_weight _ _ _),lintegral_weight hα hβ ha hb]
  finiteness

lemma budget (h : Side D α β a b z g) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hmax : b ≤ cutHeight β) (hp : α < p) (hp₂ : p < 2) :
    4 * (∫⁻ y, ‖g y‖ₑ ^ p ∂intensity 2 α) ≤
      ENNReal.ofReal ((1+D.bound)^2 * cost α β p D.t * mark α a b z.2.2 ^ p) := by
  rcases h with ⟨τ,r,hτ,_,hr,hs⟩
  have hp₀ := (zero_lt_one.trans (hα.trans hp)).le
  have hm := mark_nn hα h₂ ha.le b z.2.2
  have hd := bound_nn D
  have hc := cost_nn hα hβ hp hp₂ D.ht.le
  have hA : D.bound ^ p ≤ (1+D.bound)^2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow hd (le_add_of_nonneg_left zero_le_one) hp₀).trans
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hd) hp₂.le)
  refine (mul_le_mul' le_rfl (lintegral_mono fun y =>
    ENNReal.rpow_le_rpow (hs y) hp₀)).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hd hm) hp₀,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hτ.lintegral_comp ((link_meas (measurable_weight _ _ _) _).pow_const p),
    mul_left_comm]
  refine (mul_le_mul' le_rfl (link_budget hα hβ ha hb hmax hp hp₂ r hr.1 hr.2)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow hd hm,mul_right_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hc) (Real.rpow_nonneg hm _))

lemma power (h : Side D α β a b z g) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hmax : b ≤ cutHeight β) (hp : α < p) (hp₂ : p < 2) (hm : Measurable g) :
    Power P p (fun ω => single α g (N ω))
      ((1+D.bound)^2 * cost α β p D.t * mark α a b z.2.2 ^ p) := by
  have hi := h.integ hα hβ ha hb hm
  have hf := First.const (P:=P) (N:=N) hm hi
  have h₀ := cost_nn hα hβ hp hp₂ D.ht.le
  have hw := mark_nn hα h₂ ha.le b z.2.2
  refine Power.of_lintegral (single_meas α hm) (zero_lt_one.trans (hα.trans hp)).le
    (by positivity) ?_
  refine (compInt_uniform (meckeOn_of_satisfiesMecke hN univ) hf.meas hf.pred hf.finite
    (hα.trans hp) hp₂).trans ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact h.budget hα h₂ hβ ha hb hmax hp hp₂

end Side

end NonlinearEW.Sharp
