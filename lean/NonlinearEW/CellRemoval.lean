import NonlinearEW.CellVolterra
import NonlinearEW.CutoffBand

/-! Removing the response regularization below a fixed upper mark. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}

def smooth (ha : 1 < α) (hb : 0 ≤ β) (n : ℕ) :=
  softened ha hb (level_pos zero_lt_one n)

def capped (ha : 1 < α) (hb : 0 ≤ β) (L : ℝ) (n : ℕ) : Response α where
  fn := (Ioc 0 L).indicator (smooth ha hb n).fn
  meas := (smooth ha hb n).meas.indicator measurableSet_Ioc
  nn _ := indicator_nonneg (fun _ _ => (smooth ha hb n).nn _) _
  fin := (smooth ha hb n).fin.indicator measurableSet_Ioc

def band (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 < L) (n : ℕ) : Response α where
  fn z := (weight β (level L n) L z).toReal
  meas := (measurable_weight _ _ _).ennreal_toReal
  nn _ := ENNReal.toReal_nonneg
  fin := integrable_toReal_of_lintegral_ne_top (measurable_weight _ _ _).aemeasurable
    (by rw [lintegral_weight ha hb (level_pos hL n) (level_le hL.le n)]; finiteness)

variable (ha : 1 < α) (hb : 0 ≤ β) (hL : 0 < L)

theorem band_w (n : ℕ) : (band ha hb hL n).w = weight β (level L n) L := by
  ext1 z
  apply ENNReal.ofReal_toReal
  unfold weight indicator
  split <;> finiteness

theorem band_value (n : ℕ) (N : Kernel Ω Point) (q : Base) :
    (fun ω => (band ha hb hL n).val (N ω) q) =
      Profile.flat.bandAt N α β (level L n) L q := by
  have h := (band ha hb hL n).total
  rw [band_w,lintegral_weight ha hb (level_pos hL n) (level_le hL.le n)] at h
  have hd := (ENNReal.ofReal_eq_ofReal_iff
    (mass_nonneg ha hb (level_pos hL n) (level_le hL.le n)) (band ha hb hL n).positive).mp h
  unfold Response.val Response.series
  rw [band_w, ← hd]
  rfl

theorem capped_dom (L : ℝ) (n : ℕ) (z : ℝ) :
    (capped ha hb L n).fn z ≤ (weight β 0 L z).toReal := by
  by_cases h : z ∈ Ioc (0:ℝ) L
  · simp only [capped,indicator_of_mem h,weight,
      ENNReal.toReal_ofReal (mul_nonneg hb h.1.le)]
    exact soft_bound hb (level_pos zero_lt_one n).le α h.1.le
  simp [capped,h,weight]

theorem band_dom (n : ℕ) (z : ℝ) :
    (band ha hb hL n).fn z ≤ (weight β 0 L z).toReal := by
  have h : Ioc (level L n) L ⊆ Ioc 0 L := Ioc_subset_Ioc_left (level_pos hL n).le
  apply ENNReal.toReal_mono
  · unfold weight indicator; split <;> finiteness
  exact indicator_le_indicator_of_subset h (fun _ => zero_le) z

include ha hb in
theorem energy_dom (a : Response α) (hd : ∀ z, a.fn z ≤ (weight β 0 L z).toReal)
    (hp : α < p) :
    a.energy p ≤ ENNReal.ofReal (cap α β L p) := by
  apply le_trans _ (mark_bound ha hb le_rfl hp)
  exact lintegral_mono fun z => ENNReal.rpow_le_rpow
    ((ENNReal.ofReal_le_ofReal (hd z)).trans ENNReal.ofReal_toReal_le)
      (zero_lt_one.trans (ha.trans hp)).le

lemma gap_dom (n : ℕ) (z : ℝ) :
    (capped ha hb L n).changeW (band ha hb hL n) z ≤ weight β 0 L z := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ((band ha hb hL n).nn z)).trans (capped_dom ha hb L n z),
    (sub_le_self _ ((capped ha hb L n).nn z)).trans (band_dom ha hb hL n z)⟩

lemma gap_point (z : ℝ) :
    Tendsto (fun n => (capped ha hb L n).changeW (band ha hb hL n) z)
      atTop (𝓝 0) := by
  by_cases hz : z ∈ Ioc 0 L
  · have hlevel : ∀ᶠ n in atTop, z ∈ Ioc (level L n) L := by
      filter_upwards [(level_zero L).eventually (gt_mem_nhds hz.1)] with n hn using ⟨hn,hz.2⟩
    have ht := ((((level_zero 1).mul_const (z^(-α))).neg.rexp).const_mul
      (β*z)).sub_const (β*z)
    have ht' := (ENNReal.continuous_ofReal.tendsto _).comp ht.abs
    simp only [Function.comp_def,zero_mul,neg_zero,Real.exp_zero,mul_one,sub_self,abs_zero,ENNReal.ofReal_zero] at ht'
    apply ht'.congr'
    filter_upwards [hlevel] with n hn
    simp only [Response.changeW,capped,band,smooth,softened,soft,weight,
      indicator_of_mem hz,indicator_of_mem hn,max_eq_left hz.1.le,
      ENNReal.toReal_ofReal (mul_nonneg hb hz.1.le)]
  · apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => le_antisymm bot_le <| by simpa [weight,hz] using gap_dom ha hb hL n z

theorem gap_limit (hp : α < p) :
    Tendsto (fun n => (capped ha hb L n).gap (band ha hb hL n) p) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  have h := tendsto_lintegral_of_dominated_convergence (μ:=levyMeasure α)
    (F:=fun n z => ((capped ha hb L n).changeW (band ha hb hL n) z)^p)
    (f:=fun _ => 0) (fun z => weight β 0 L z ^ p)
    (fun n => ((capped ha hb L n).change_meas _).pow_const p)
    (fun n => ae_of_all _ fun z => ENNReal.rpow_le_rpow (gap_dom ha hb hL n z) hp0.le)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mark_bound ha hb le_rfl hp))
    (ae_of_all _ fun z => by
      simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos hp0] using
        (ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp (gap_point ha hb hL z))
  rw [lintegral_zero] at h
  exact h

end NonlinearEW.Cells
