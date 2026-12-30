import NonlinearEW.ConfigVersion

/-! The configuration law and its null sets under insertion of one point. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Configuration

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {P : Measure A}
    {μ : Measure S} {N : Kernel A S}
variable [IsProbabilityMeasure P] [SigmaFinite μ]

lemma good_samples (hN : SatisfiesMecke N P μ) : ∀ᵐ ω ∂P, N ω ∈ good μ := by
  refine ae_all_iff.mpr fun n => ?_
  have hm := measurableSet_spanningSets μ n
  have hi : Measurable ((spanningSets μ n).indicator (1 : S → ℝ≥0∞)) :=
    measurable_const.indicator hm
  have he := hN.mecke (fun p _ => (spanningSets μ n).indicator (1 : S → ℝ≥0∞) p)
    (hi.comp measurable_fst) (hi.comp measurable_fst)
  simp only [lintegral_indicator_one hm, lintegral_const,measure_univ,mul_one] at he
  exact (ae_lt_top (N.measurable_coe hm)
    (he.trans_ne (measure_spanningSets_lt_top μ n).ne)).mono fun _ h => h.ne

lemma samples (hN : SatisfiesMecke N P μ) :
    ∀ᵐ m ∂P.map N, count μ m = m := by
  classical
  have hh : ∀ᵐ m ∂P.map N, m ∈ good μ :=
    (ae_map_iff N.measurable.aemeasurable (good_meas μ)).mpr (good_samples hN)
  exact hh.mono fun m hm => (count_apply μ m).trans (ite_eq_left hm)

lemma arrive : Measurable (fun v : S × Measure S => (v.1,v.2 + Measure.dirac v.1)) :=
  measurable_fst.prodMk (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst))

lemma first {G : S × Measure S → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun m => ∫⁻ x, G (x,m) ∂count μ m) :=
  Measurable.lintegral_kernel_prod_right' (κ:=count μ) (hG.comp measurable_swap)

lemma last {G : S × Measure S → ℝ≥0∞} (hG : Measurable G) (x : S) :
    Measurable (fun m => G (x,m + Measure.dirac x)) :=
  (hG.comp arrive).comp (measurable_const.prodMk measurable_id)

lemma raw (hN : SatisfiesMecke N P μ) {G : S × Measure S → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ m, ∫⁻ x, G (x,m) ∂count μ m ∂P.map N) =
      ∫⁻ x, ∫⁻ m, G (x,m + Measure.dirac x) ∂P.map N ∂μ := by
  classical
  rw [lintegral_map (first hG) N.measurable]
  calc
    _ = ∫⁻ ω, ∫⁻ x, G (x,N ω) ∂N ω ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_samples hN] with ω hω
      rw [count_apply,ite_eq_left hω]
    _ = ∫⁻ x, ∫⁻ ω, G (x,N ω + Measure.dirac x) ∂P ∂μ := by
      have hm : Measurable (fun v : S × A => (v.1,N v.2)) :=
        measurable_fst.prodMk (N.measurable.comp measurable_snd)
      exact hN.mecke (fun x m => G (x,m)) (hG.comp hm) ((hG.comp arrive).comp hm)
    _ = _ := lintegral_congr fun x => (lintegral_map (last hG x) N.measurable).symm

/-- Inserting one point sampled from the intensity preserves almost sure
properties of the configuration, for almost every insertion point. -/
lemma insertion (hN : SatisfiesMecke N P μ) {p : Measure S → Prop}
    (hp : ∀ᵐ m ∂P.map N, p m) : ∀ᵐ x ∂μ, ∀ᵐ m ∂P.map N, p (m + Measure.dirac x) := by
  let B := toMeasurable (P.map N) {m | ¬p m}
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have h0 : (P.map N) B = 0 := by
    unfold B
    rw [MeasureTheory.measure_toMeasurable]
    exact ae_iff.mp hp
  let G (v : S × Measure S) := B.indicator (1 : Measure S → ℝ≥0∞) v.2
  have hG : Measurable G := (measurable_const.indicator hB).comp measurable_snd
  have hz : (∫⁻ x, ∫⁻ m, G (x,m + Measure.dirac x) ∂P.map N ∂μ) = 0 := by
    rw [←raw hN hG]
    refine (lintegral_eq_zero_iff (first hG)).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with m hm
    simp [G,hm]
  have ht := (lintegral_eq_zero_iff
    (Measurable.lintegral_prod_right' (ν:=P.map N) (hG.comp arrive))).mp hz
  filter_upwards [ht] with x hx
  have hw := (lintegral_eq_zero_iff (μ:=P.map N) (last hG x)).mp hx
  filter_upwards [hw] with m hm
  by_contra h
  have hb : m + Measure.dirac x ∈ B := subset_toMeasurable _ _ h
  simp [G,hb] at hm

end NonlinearEW.Configuration
