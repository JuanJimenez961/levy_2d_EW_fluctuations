import NonlinearEW.ThinEscape

/-! A subsequence criterion for tightness of real laws. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


variable {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

def laws (μ : ℕ → ProbabilityMeasure ℝ) := range fun n => (μ n : Measure ℝ)

lemma tight_of_law (h : Tendsto μ atTop (𝓝 ν)) : IsTightMeasureSet (laws μ) := by
  refine (isTightMeasureSet_of_isCompact_closure
    (h.isCompact_insert_range.closure_of_subset (subset_insert ν (range μ)))).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_range_self n,rfl⟩

lemma first_terms (μ : ℕ → ProbabilityMeasure ℝ) (m : ℕ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ n < m, (μ n : Measure ℝ) Kᶜ ≤ ε := by
  have h := isTightMeasureSet_of_isCompact_closure
    (((finite_Iio m).image μ).isCompact.closure)
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε he
  refine ⟨K,hK,fun n hn => hb (μ n) ?_⟩
  exact ⟨_,mem_image_of_mem μ hn,rfl⟩

lemma tight_subseq
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν, Tendsto (fun n => μ (φ (ψ n))) atTop (𝓝 ν)) :
    IsTightMeasureSet (laws μ) := by
  by_contra hn
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hn
  push Not at hn
  obtain ⟨ε,he,he'⟩ := hn
  have ho (m : ℕ) : ∃ n, m ≤ n ∧ ε < (μ n : Measure ℝ) (Metric.closedBall 0 m)ᶜ := by
    obtain ⟨K,hK,hK'⟩ := first_terms μ m he
    obtain ⟨_,⟨n,rfl⟩,hx⟩ := he' _ (hK.union (isCompact_closedBall 0 m))
    refine ⟨n,?_,hx.trans_le (measure_mono (compl_subset_compl.mpr subset_union_right))⟩
    by_contra! hl
    exact (not_lt_of_ge (hK' n hl))
      (hx.trans_le (measure_mono (compl_subset_compl.mpr subset_union_left)))
  choose φ hφ hp using ho
  obtain ⟨ψ,hψ,ν,hν⟩ := h φ (tendsto_atTop_mono hφ tendsto_id)
  obtain ⟨K,hK,hk⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (tight_of_law hν) ε he
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  obtain ⟨n,hn⟩ := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    hψ.tendsto_atTop).eventually_ge_atTop R |>.exists
  exact (not_lt_of_ge (hk _ (mem_range_self n))) ((hp (ψ n)).trans_le
    (measure_mono (compl_subset_compl.mpr (hR.trans (Metric.closedBall_subset_closedBall hn)))))


lemma tight_ball (h : IsTightMeasureSet (laws μ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, 1/2 ≤ (μ n : Measure ℝ).real (Metric.closedBall 0 R) := by
  obtain ⟨K,hK,hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h
    (ENNReal.ofReal (1/2)) (by positivity)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  refine ⟨max 1 R,lt_max_of_lt_left zero_lt_one,fun n => ?_⟩
  have ht : (μ n : Measure ℝ).real (Metric.closedBall 0 (max 1 R))ᶜ ≤ 1/2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_mono
      (compl_subset_compl.mpr (hR.trans (Metric.closedBall_subset_closedBall
        (le_max_right 1 R))))).trans (hk _ (mem_range_self n)))
  rw [probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet] at ht
  linarith

lemma not_tight_of_escape {φ : ℕ → ℕ}
    (h : ∀ r : ℝ, 0 < r → Tendsto
      (fun n => (μ (φ n) : Measure ℝ).real (Metric.closedBall 0 r)) atTop (𝓝 0)) :
    ¬ IsTightMeasureSet (laws μ) := by
  intro ht
  obtain ⟨r,hr,hc⟩ := tight_ball ht
  exact (by norm_num : ¬ (1:ℝ)/2 ≤ 0)
    (ge_of_tendsto (h r hr) (Eventually.of_forall (fun n => hc (φ n))))

lemma open_support (h : Tendsto μ atTop (𝓝 ν))
    {x : ℝ} (hν : 0 < (ν : Measure ℝ) (Iio x)) :
    ∀ᶠ n in atTop, 0 < (μ n : Measure ℝ) (Iio x) :=
  eventually_lt_of_lt_liminf (hν.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_Iio))

lemma gaussian_left (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    0 < gaussianReal 0 v (Iio x) := by
  by_contra! hn
  have h := (gaussianReal_absolutelyContinuous' 0 hv.ne') (nonpos_iff_eq_zero.mp hn)
  simp at h

end NonlinearEW.Threshold
