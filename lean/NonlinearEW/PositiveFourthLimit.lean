import NonlinearEW.PositiveOrderedFourth
import NonlinearEW.OrderedHilbert

/-!
# Fourth moments on the square-integrable domain

Truncation by support preserves every marginal inequality pointwise.
The isometry and lower semicontinuity remove the first moment assumption.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Moment
open NonlinearEW.Ordered (Domain simplex I)
open NonlinearEW.Compensator
open StablePAM.SectionFour

variable {A : Type} [MeasurableSpace A] {ν : Measure A} [SigmaFinite ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {k : ℕ} {T : A → ℝ} {F : A → Ordered.Path (Fin d → ℝ) → ℝ}

def spanCut (ν : Measure A) [SigmaFinite ν] (f : A → ℝ) (n : ℕ) :=
  (spanningSets ν n).indicator f

theorem spanCut_domain {f : A → ℝ} (hm : Measurable f) (hf : MemLp f 2 ν) (n : ℕ) :
    Domain ν (spanCut ν f n) := by
  have hs := measurableSet_spanningSets ν n
  have : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
    isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ν n).ne
  exact ⟨hm.indicator hs, (integrable_indicator_iff hs).mpr
    ((hf.restrict _).integrable (by norm_num)), hf.indicator hs.nullMeasurableSet⟩

theorem spanCut_le (f : A → ℝ) (n : ℕ) (a : A) :
    ‖spanCut ν f n a‖ₑ ^ 2 ≤ ‖f a‖ₑ ^ 2 := by
  by_cases ha : a ∈ spanningSets ν n <;> simp [spanCut,ha]

theorem spanCut_tendsto {f : A → ℝ} (hm : Measurable f) (hf : MemLp f 2 ν) :
    Tendsto (fun n => (spanCut_domain hm hf n).lp.toLp (spanCut ν f n))
      atTop (𝓝 (hf.toLp f)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (spanCut ν f)
    (fun n => (spanCut_domain hm hf n).lp) f hf]
  have hfin : (∫⁻ a, ‖f a‖ₑ ^ 2 ∂ν) ≠ ∞ := by
    simp_rw [← eNorm_pow]
    exact ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).hasFiniteIntegral.ne
  have hlim : Tendsto (fun n => ∫⁻ a, ‖(spanCut ν f n - f) a‖ₑ ^ 2 ∂ν) atTop
      (𝓝 (∫⁻ _ : A, (0:ℝ≥0∞) ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun a => ‖f a‖ₑ ^ 2)
      ?_ ?_ hfin ?_
    · exact Eventually.of_forall fun n => ((spanCut_domain hm hf n).meas.sub hm).eNorm.pow_const _
    · filter_upwards with n
      filter_upwards with a
      by_cases ha : a ∈ spanningSets ν n <;> simp [spanCut,ha]
    · filter_upwards with a
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_spanningSets ν a] with n hn
      simp [spanCut,hn]
  rw [lintegral_zero] at hlim
  have hp := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at hp
  refine hp.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    ((spanCut_domain hm hf n).meas.sub hm).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [comp_apply,ENNReal.rpow_two]

omit [IsProbabilityMeasure P] in
theorem fourth_closed {G : ℕ → Lp ℝ 2 P} {f : Lp ℝ 2 P} {R : ℝ≥0∞}
    (ht : Tendsto G atTop (𝓝 f))
    (hb : ∀ n, (∫⁻ ω, ‖G n ω‖ₑ ^ 4 ∂P) ≤ R) :
    (∫⁻ ω, ‖f ω‖ₑ ^ 4 ∂P) ≤ R := by
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hm (n : ℕ) : Measurable fun ω => ‖G (u n) ω‖ₑ ^ 4 :=
    (Lp.stronglyMeasurable _).measurable.eNorm.pow_const _
  refine le_trans ?_ ((lintegral_liminf_le (μ := P) (u := atTop) hm).trans
    (liminf_le_of_le (by isBoundedDefault) ?_))
  · refine lintegral_mono_ae ?_
    filter_upwards [hu] with ω hω
    have h := (hω.pow 4).eNorm
    simp only [eNorm_pow] at h
    exact h.liminf_eq.ge
  · intro b h
    obtain ⟨n, hn⟩ := h.exists
    exact hn.trans (hb _)

theorem estimate_mono {v w : ℝ≥0∞} (k : ℕ) (R : ℝ≥0∞) (h : v ≤ w) :
    estimate k R v ≤ estimate k R w := by
  unfold estimate
  gcongr

theorem orderedL2_fourth (hN : SatisfiesMecke N P (intensity d α))
    {t : ℝ} {f : Ordered.Path (Fin d → ℝ) → ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (simplex (intensity d α) k t))
    {R : ℝ≥0∞} (hR : Marginals (intensity d α) k (orderedSquare k t f) R) :
    (∫⁻ ω, ‖Ordered.integralL2 hN k t (hf.toLp f) ω‖ₑ ^ 4 ∂P) ≤
      estimate k R (∫⁻ p, ‖f p‖ₑ ^ 2 ∂simplex (intensity d α) k t) := by
  let ν := simplex (intensity d α) k t
  refine fourth_closed ((Ordered.integralL2 hN k t).continuous.continuousAt.tendsto.comp
    (spanCut_tendsto hm hf)) ?_
  intro n
  have hR' : Marginals (intensity d α) k (orderedSquare k t (spanCut ν f n)) R := by
    refine hR.mono fun p => ?_
    by_cases hp : Ordered.before k t p
    · simp [orderedSquare,indicator,hp]
      exact spanCut_le f n p
    · simp [orderedSquare,indicator,hp]
  refine le_of_eq_of_le ?_ ((ordered_fourth hN (spanCut_domain hm hf n) hR').trans
    (estimate_mono _ _ (lintegral_mono (spanCut_le f n))))
  apply lintegral_congr_ae
  filter_upwards [Ordered.integralL2_ae hN (spanCut_domain hm hf n)] with ω hω
  simp only [comp_apply,hω]

end Moment
end NonlinearEW.Positive
