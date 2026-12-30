import NonlinearEW.CellMass

/-!
# Cost of keeping only the largest jump

On the event of at most one mark above r, the omitted mass is bounded by
the mass below r. The count argument allows arbitrary measurable cells.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}


def small (w : ℝ → ℝ≥0∞) (r : ℝ) := (Iic r).indicator w

lemma small_meas {w : ℝ → ℝ≥0∞} (hw : Measurable w) (r : ℝ) :
    Measurable (small w r) := hw.indicator measurableSet_Iic

def retained (α β δ : ℝ) (D : Set Base) (m : Config) :=
  softWeight α β δ (largest D m).toReal

lemma retained_meas (hd : MeasurableSet D) (α β δ : ℝ) :
    Measurable (retained α β δ D) :=
  (softWeight_meas _ _ _).comp (largest_meas hd).ennreal_toReal

lemma retained_finite (α β δ : ℝ) (D : Set Base) (m : Config) : retained α β δ D m ≠ ∞ :=
  ENNReal.ofReal_ne_top

lemma retained_real (hb : 0 ≤ β) (α δ : ℝ) (D : Set Base) (m : Config) :
    (retained α β δ D m).toReal = evalMark α β δ (largest D m) :=
  ENNReal.toReal_ofReal (soft_nn hb _ _ _)

lemma high_sub (D : Set Base) (r : ℝ) : high D r ⊆ zone D := fun _ h => h.1

lemma softWeight_mono (ha : 0 < α) (hb : 0 ≤ β) (hd : 0 ≤ δ) : Monotone (softWeight α β δ) :=
  fun _ _ e => ENNReal.ofReal_le_ofReal (soft_mono ha hb hd e)

lemma raw_ge {m : Config} (ha : 0 < α) (hb : 0 ≤ β) (hδ : 0 ≤ δ)
    (hd : MeasurableSet D) (hm : 1 ≤ m (high D r)) :
    softWeight α β δ r ≤ raw (softWeight α β δ) D m := by
  calc
    _ ≤ softWeight α β δ r * m (high D r) := le_mul_of_one_le_right' hm
    _ = ∫⁻ _ in high D r, softWeight α β δ r ∂m := by rw [setLIntegral_const]
    _ ≤ ∫⁻ p in high D r, softWeight α β δ p.2.2 ∂m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := m) (high_meas hd r)] with p hp
      exact softWeight_mono ha hb hδ hp.2.le
    _ ≤ _ := lintegral_mono_set (high_sub _ _)

omit [IsSFiniteKernel N] in
theorem retained_le_raw (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α)
    (hb : 0 ≤ β) (hδ : 0 ≤ δ) (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    ∀ᵐ ω ∂P, retained α β δ D (N ω) ≤ raw (softWeight α β δ) D (N ω) := by
  have hh (q : ℚ) : ∀ᵐ ω ∂P, 0 < (q:ℝ) → ENNReal.ofReal q < largest D (N ω) →
      softWeight α β δ q ≤ raw (softWeight α β δ) D (N ω) := by
    by_cases hq : 0 < (q:ℝ)
    · filter_upwards [ae_count_nat hN (high_meas hd _) (high_finite ha hd hf hq)] with ω he
      intro _ h
      apply raw_ge ha hb hδ hd
      obtain ⟨k,hk⟩ := he
      have hn : N ω (high D q) ≠ 0 := mt (largest_le _ _ hq.le).mpr (not_le.mpr h)
      rw [hk]
      cases k with
      | zero => simp [hk] at hn
      | succ k => exact_mod_cast Nat.succ_pos k
    · exact ae_of_all _ fun _ e => (hq e).elim
  filter_upwards [ae_all_iff.mpr hh] with ω hω
  let z := (largest D (N ω)).toReal
  have hnn : 0 ≤ z := ENNReal.toReal_nonneg
  rcases hnn.eq_or_lt with he|hz
  · show softWeight α β δ z ≤ _
    simp [softWeight,← he]
  by_contra! h
  have he : ∀ᶠ x in 𝓝 z, raw (softWeight α β δ) D (N ω) < softWeight α β δ x :=
    (ENNReal.tendsto_ofReal (soft_cont hz α β δ)).eventually (lt_mem_nhds h)
  obtain ⟨a,b,⟨haz,hzb⟩,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.and (lt_mem_nhds hz))
  obtain ⟨q,haq,hq⟩ := exists_rat_btwn haz
  obtain ⟨hg,hq'⟩ := ht ⟨haq, hq.trans hzb⟩
  have hL := (ENNReal.ofReal_lt_ofReal_iff hz).mpr hq
  exact not_le.mpr hg (hω q hq' (hL.trans_le ENNReal.ofReal_toReal_le))

theorem high_le_retained {m : Config} (ha : 0 < α) (hb : 0 ≤ β) (hδ : 0 ≤ δ)
    (hm : m (high D r) ≤ 1) (hl : largest D m ≠ ∞) :
    (∫⁻ p in high D r, softWeight α β δ p.2.2 ∂m) ≤ retained α β δ D m := by
  have hu : ∀ᵐ p ∂m.restrict (zone D), ENNReal.ofReal p.2.2 ≤ largest D m := ae_le_essSup
  apply le_trans (b := ∫⁻ _ in high D r, retained α β δ D m ∂m)
  · apply lintegral_mono_ae
    filter_upwards [ae_mono (Measure.restrict_mono (high_sub D r) (le_refl m)) hu] with p hp
    apply softWeight_mono ha hb hδ
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hp.trans_eq (ENNReal.ofReal_toReal hl).symm)
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' hm

lemma split_raw {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hd : MeasurableSet D) (m : Config) (r : ℝ) :
    raw w D m = raw (small w r) D m + ∫⁻ p in high D r, w p.2.2 ∂m := by
  unfold raw
  rw [← lintegral_indicator (zone_meas hd), ← lintegral_indicator (zone_meas hd),
    ← lintegral_indicator (high_meas hd r), ← lintegral_add_right _
      (show Measurable ((high D r).indicator (fun p => w p.2.2)) from
        (hw.comp measurable_snd.snd).indicator (high_meas hd r))]
  apply lintegral_congr
  intro p
  by_cases h : loc p ∈ D <;> by_cases e : r < p.2.2 <;>
    simp [zone,high,small,h,e,← not_lt]

def size (k : ℕ) := ((k:ℝ)+1)⁻¹
lemma size_pos (k : ℕ) : 0 < size k := by unfold size; positivity
lemma size_limit : Tendsto size atTop (𝓝 0) := by
  have hd : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact hd.inv_tendsto_atTop

def mesh (α : ℝ) (k : ℕ) := ENNReal.ofReal (size k ^ (α+1))

lemma mesh_pos (α : ℝ) (k : ℕ) : 0 < mesh α k := by
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (size_pos _) _)

def error (α β δ : ℝ) (k : ℕ) :=
  (∫⁻ z, small (softWeight α β δ) (size k) z ∂levyMeasure α) +
  (∫⁻ z, softWeight α β δ z ∂levyMeasure α) * ENNReal.ofReal (size k)

theorem error_limit (ha : 1 < α) (hb : 0 ≤ β) (hδ : 0 < δ) :
    Tendsto (error α β δ) atTop (𝓝 0) := by
  let w := softWeight α β δ
  have hf := softWeight_finite ha hb hδ
  have h1 : Tendsto (fun k => ∫⁻ z, small w (size k) z ∂levyMeasure α) atTop (𝓝 0) := by
    have he : (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂levyMeasure α) = 0 := lintegral_zero
    rw [← he]
    apply tendsto_lintegral_of_dominated_convergence w (fun k =>
      small_meas (softWeight_meas _ _ _) (size k)) _ hf
    · refine ae_of_all _ fun z => ?_
      by_cases hz : 0 < z
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [size_limit.eventually (gt_mem_nhds hz)] with k hk
        exact (indicator_of_notMem (show z ∉ Iic (size k) from not_le.mpr hk) w).symm
      have hw : softWeight α β δ z = 0 := by simp [softWeight,soft,max_eq_right (le_of_not_gt hz)]
      simp [small,indicator,hw]
    · exact fun _ => ae_of_all _ fun _ => indicator_le_self' (fun _ _ => bot_le) _
  have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal size_limit) (.inr hf)
  rw [ENNReal.ofReal_zero,mul_zero] at h2
  simpa only [add_zero] using! h1.add h2

omit [IsSFiniteKernel N] in
theorem cell_bound (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    (hb : 0 ≤ β) (hδ : 0 < δ) (hd : MeasurableSet D) {k : ℕ} (hk : volume D ≤ mesh α k) :
    (∫⁻ ω, raw (softWeight α β δ) D (N ω) - retained α β δ D (N ω) ∂P) ≤
      volume D * error α β δ k := by
  let w := softWeight α β δ
  have hr := size_pos k
  have hw := softWeight_meas α β δ
  have hf : volume D ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have ha' := zero_lt_one.trans ha
  have eh : volume D * ENNReal.ofReal (size k ^ (-α)) ≤ ENNReal.ofReal (size k) := by
    apply (mul_le_mul_left hk _).trans
    rw [mesh,← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),← Real.rpow_add hr]
    simp [show α+1+-α = 1 by ring]
  calc
    _ ≤ ∫⁻ ω, raw (small w (size k)) D (N ω) + extra w D (size k) (N ω) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [largest_finite hN ha' hd hf] with ω hω
      by_cases hg : 1 < N ω (high D (size k))
      · rw [extra,indicator_of_mem (show N ω ∈ {m : Config | 1 < m (high D (size k))} from hg)]
        exact (tsub_le_self.trans (le_add_left le_rfl))
      · rw [split_raw hw hd _ (size k)]
        apply tsub_le_iff_right.mpr
        exact add_le_add (le_add_right le_rfl) (high_le_retained ha' hb hδ.le (not_lt.mp hg) hω)
    _ ≤ _ := by
      rw [lintegral_add_right _ (show Measurable (fun ω => extra w D (size k) (N ω)) from
        (extra_meas hw hd).comp N.measurable), mean_raw hN (small_meas hw _) hd,
        error,mul_add, ← mul_assoc]
      exact add_le_add le_rfl ((mean_extra hN ha' hr hw hd hf).trans (mul_le_mul_right eh _))

end NonlinearEW.Cells
