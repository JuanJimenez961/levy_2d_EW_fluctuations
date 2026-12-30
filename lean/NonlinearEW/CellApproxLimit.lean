import NonlinearEW.CellRemoval
import NonlinearEW.CutoffUniform

/-! The upper cutoff can be removed uniformly in the softening parameter. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}
variable (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 < L)

namespace Response
variable (a : Response α)

theorem val_meas (N : Kernel Ω Point) [IsSFiniteKernel N] (q : Base) :
    Measurable (fun ω => a.val (N ω) q) := by
  have h := (a.series_meas N).comp
    (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  exact h.ennreal_toReal

omit [IsSFiniteKernel N] in
include hN in
theorem moment_val (b : Response α) (p : ℝ) (q : Base) :
    (∫⁻ ω, ‖a.val (N ω) q-b.val (N ω) q‖ₑ^p ∂P) =
      moment N P p (a.U-b.U) q := by
  apply lintegral_congr_ae
  filter_upwards [a.value_eq hN,b.value_eq hN] with ω h₁ h₂
  rw [Pi.sub_apply,Pi.sub_apply,h₁,h₂]

end Response

include hN hL in
theorem capped_band_limit (hp : α < p) (hp2 : p < 2) (q : Base) (hq : 0 ≤ q.1) :
    Tendsto (fun n => eLpNorm ((fun ω => (capped ha hb L n).val (N ω) q) -
      Profile.flat.bandAt N α β (level L n) L q) 1 P) atTop (𝓝 0) := by
  let A := fun n => capped ha hb L n
  let B := fun n => band ha hb hL n
  let D := fun n => (A n).gap (B n) p
  let H := heatMomentCost 2 p (rate α β L p)
  have hp1 := ha.trans hp
  have hp0 := zero_lt_one.trans hp1
  have hf (n : ℕ) : D n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans
      (lintegral_mono fun z => ENNReal.rpow_le_rpow (gap_dom ha hb hL n z) hp0.le)
        (mark_bound ha hb le_rfl hp))
  have ht : Tendsto D atTop (𝓝 0) := gap_limit ha hb hL hp
  have he : Tendsto (fun n => ENNReal.ofReal (2 * (8 * (D n).toReal * H)) * envelope α β L p q)
      atTop (𝓝 0) := by
    have hv := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have hr := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (((hv.const_mul 8).mul_const H).const_mul 2)) (b:=envelope α β L p q)
      (Or.inr (show envelope α β L p q ≠ ∞ from ENNReal.ofReal_ne_top))
    simpa only [Function.comp_def,ENNReal.toReal_zero,mul_zero,zero_mul,ENNReal.ofReal_zero] using hr
  have hr := (ENNReal.continuous_rpow_const (y:=1/p)).continuousAt.tendsto.comp he
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ => zero_le) ?_
  intro n
  dsimp only [Function.comp_apply]
  rw [← band_value ha hb hL n]
  refine (eLpNorm_le_eLpNorm_of_exponent_le (Cutoff.one_le hp1)).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    (((A n).val_meas N q).sub ((B n).val_meas N q)).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [Pi.sub_apply]
  rw [Response.moment_val hN]
  exact ENNReal.rpow_le_rpow ((A n).stability (B n) hN ha hb hL.le hp hp2
    (energy_dom ha hb _ (capped_dom ha hb L n) hp)
    (energy_dom ha hb _ (band_dom ha hb hL n) hp)
    (ENNReal.toReal_nonneg (a:=D n)) (ENNReal.ofReal_toReal (hf n)).symm.le q hq)
    (one_div_pos.mpr hp0).le

include hN hL in
lemma capped_limit (hal : α < 2) (q : Base) (hq : 0 ≤ q.1) :
    Tendsto (fun n => eLpNorm ((fun ω => (capped ha hb L n).val (N ω) q) -
      Profile.flat.bandLimit N α β L q) 1 P) atTop (𝓝 0) := by
  let p := (α+2)/2
  have hp : α < p := by unfold p; linarith
  have hp2 : p < 2 := by unfold p; linarith
  have h₁ := capped_band_limit hN ha hb hL hp hp2 q hq
  have h₂ := (Profile.flat.band_l1 hN ha hb hL hp hp2 q hq).comp
    (show Tendsto (level L) atTop (𝓝[>] 0) from tendsto_nhdsWithin_iff.mpr
      ⟨level_zero L,Eventually.of_forall (level_pos hL)⟩)
  have h := h₁.add h₂
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => triangle _ _ _)

end NonlinearEW.Cells
