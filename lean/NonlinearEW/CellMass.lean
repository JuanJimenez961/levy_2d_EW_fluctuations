import NonlinearEW.SoftMarks

/-!
# Raw mass of a cell and the contribution from repeated large marks
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {w : ℝ → ℝ≥0∞}

def raw (w : ℝ → ℝ≥0∞) (D : Set Base) (m : Config) := ∫⁻ p in zone D, w p.2.2 ∂m

theorem raw_meas (hw : Measurable w) (hd : MeasurableSet D) : Measurable (raw w D) :=
  (Measure.measurable_lintegral (hw.comp measurable_snd.snd)).comp
    (measurable_restrict_measure (zone_meas hd))

lemma raw_intensity (hw : Measurable w) (hd : MeasurableSet D) (α : ℝ) :
    raw w D (intensity 2 α) = volume D * ∫⁻ z, w z ∂levyMeasure α := by
  have hm : Measurable ((zone D).indicator (fun p => w p.2.2)) := ((hw.comp measurable_snd.snd).indicator (zone_meas hd))
  have he : MeasurePreserving (⇑MeasurableEquiv.prodAssoc)
      ((volume : Measure Base).prod (levyMeasure α)) (intensity 2 α) :=
    measurePreserving_prodAssoc volume volume (levyMeasure α)
  rw [raw, ← lintegral_indicator (zone_meas hd), ← he.lintegral_comp hm,
    lintegral_prod (fun x => (zone D).indicator (fun p => w p.2.2) (MeasurableEquiv.prodAssoc x))
      (hm.comp he.measurable).aemeasurable,mul_comm,← lintegral_indicator_const hd]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact lintegral_congr fun z => indicator_of_mem (show MeasurableEquiv.prodAssoc (x,z) ∈ zone D from hx) _
  · rw [indicator_of_notMem hx]
    have hh (z : ℝ) : MeasurableEquiv.prodAssoc (x,z) ∉ zone D := hx
    simp only [indicator_of_notMem (hh _),lintegral_zero]

omit [IsSFiniteKernel N] in
theorem mean_raw (hN : SatisfiesMecke N P (intensity 2 α))
    (hw : Measurable w) (hd : MeasurableSet D) :
    ∫⁻ ω, raw w D (N ω) ∂P = volume D * ∫⁻ z, w z ∂levyMeasure α := by
  have h := (hw.comp measurable_snd.snd).indicator (zone_meas hd)
  have e := hN.mecke (fun p _ => (zone D).indicator (fun p => w p.2.2) p)
    (h.comp measurable_fst) (h.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one, lintegral_indicator (zone_meas hd)] at e
  exact e.trans (raw_intensity hw hd α)

omit [IsSFiniteKernel N] in
lemma finite_raw (hN : SatisfiesMecke N P (intensity 2 α)) (hw : Measurable w)
    (hwf : ∫⁻ z, w z ∂levyMeasure α ≠ ∞) (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    ∀ᵐ ω ∂P, raw w D (N ω) ≠ ∞ := by
  have h : Measurable (fun ω => raw w D (N ω)) := (raw_meas hw hd).comp N.measurable
  exact (ae_lt_top h ((mean_raw hN hw hd).symm ▸ ENNReal.mul_ne_top hf hwf)).mono
    fun _ hr => hr.ne

omit [IsSFiniteKernel N] in
lemma nonvoid (hN : SatisfiesMecke N P (intensity 2 α)) {A : Set Point}
    (hm : MeasurableSet A) (hf : intensity 2 α A ≠ ∞) :
    P {ω | N ω A ≠ 0} ≤ intensity 2 α A := by
  have he : {ω | N ω A ≠ 0} = {ω | N ω A = 0}ᶜ := rfl
  have hm' := measurableSet_eq_fun (N.measurable_coe hm) (measurable_const (a := 0))
  rw [he,prob_compl_eq_one_sub hm',measure_count_eq_zero hN hm hf,tsub_le_iff_right]
  have h : 1 ≤ (intensity 2 α A).toReal +
      Real.exp (-(intensity 2 α A).toReal) := by linarith [Real.add_one_le_exp (-(intensity 2 α A).toReal)]
  simpa only [ENNReal.ofReal_one,ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.exp_pos _).le,
    ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal h

def extra (w : ℝ → ℝ≥0∞) (D : Set Base) (r : ℝ) (m : Config) :=
  {m : Config | 1 < m (high D r)}.indicator (raw w D) m

lemma extra_meas (hw : Measurable w) (hd : MeasurableSet D) :
    Measurable (extra w D r) :=
  (raw_meas hw hd).indicator (measurableSet_lt measurable_const (Measure.measurable_coe (high_meas hd r)))

omit [IsSFiniteKernel N] in
/-- A second high mark costs an extra factor of the volume. No second moment
of the mark weight is used. -/
theorem mean_extra (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 0 < α) (hr : 0 < r)
    (hw : Measurable w) (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    ∫⁻ ω, extra w D r (N ω) ∂P ≤
      volume D * (∫⁻ z, w z ∂levyMeasure α) * (volume D * ENNReal.ofReal (r ^ (-α))) := by
  classical
  let A := high D r
  have hA := high_meas hd r
  let g := (zone D).indicator (fun p => w p.2.2)
  have mg : Measurable g := (hw.comp measurable_snd.snd).indicator (zone_meas hd)
  let F := fun (p : Point) (m : Config) => if 1 < m A then g p else 0
  have me : Measurable (fun x : Point × Ω => F x.1 (N x.2)) :=
    Measurable.ite (measurableSet_lt measurable_const ((N.measurable_coe hA).comp measurable_snd))
      (mg.comp measurable_fst) measurable_const
  have me' : Measurable (fun x : Point × Ω => F x.1 (N x.2 + Measure.dirac x.1)) := by
    have mm : Measurable (fun x : Point × Ω => (N x.2 + Measure.dirac x.1) A) := by
      simp only [add_apply]
      exact ((N.measurable_coe hA).comp measurable_snd).add
        ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_fst))
    exact Measurable.ite (measurableSet_lt measurable_const mm) (mg.comp measurable_fst)
      measurable_const
  have e (m : Config) : extra w D r m = ∫⁻ p, F p m ∂m := by
    by_cases h : 1 < m A
    · rw [extra,indicator_of_mem h]
      simp only [F,h,ite_true,g,lintegral_indicator (zone_meas hd),raw]
    · rw [extra,indicator_of_notMem h]
      simp only [F,h,ite_false,lintegral_zero]
  have mA : MeasurableSet {ω | N ω A ≠ 0} :=
    (measurableSet_eq_fun (N.measurable_coe hA) measurable_const).compl
  simp_rw [e]
  rw [hN.mecke F me me']
  calc
    _ ≤ ∫⁻ p, g p * P {ω | N ω A ≠ 0} ∂intensity 2 α := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← lintegral_indicator_const mA]
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : N ω A = 0
      · have hlt : ¬1 < (N ω + Measure.dirac p) A := by
          rw [add_apply, h, zero_add, not_lt]
          exact prob_le_one
        unfold F
        rw [ite_eq_right hlt]
        exact bot_le
      · rw [indicator_of_mem (show ω ∈ {ω | N ω A ≠ 0} from h)]
        unfold F
        split <;> simp
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
      have hg : ∫⁻ p, g p ∂intensity 2 α = volume D * ∫⁻ z, w z ∂levyMeasure α :=
        (lintegral_indicator (zone_meas hd) _).trans (raw_intensity hw hd α)
      rw [hg]
      exact mul_le_mul_right ((nonvoid hN hA (high_finite ha hd hf hr)).trans_eq
        (high_intensity ha hd hr)) _

end NonlinearEW.Cells
