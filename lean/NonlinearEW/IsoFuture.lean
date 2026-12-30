import NonlinearEW.IsoClosed

/-! Removing the time gap in the Gaussian independence assertion by an L² approximation. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

variable {d : ℕ}

def right (d : ℕ) (s : ℝ≥0) := {z : ST d | (s:ℝ) < z.1}

lemma right_meas (d : ℕ) (s : ℝ≥0) : MeasurableSet (right d s) :=
  measurableSet_lt measurable_const measurable_fst

def delay (x : H d) (s : ℝ≥0) : H d :=
  ((Lp.memLp x).indicator (right_meas d s).nullMeasurableSet).toLp _

lemma delay_ae (x : H d) (s : ℝ≥0) : ⇑(delay x s) =ᵐ[base d] (right d s).indicator x :=
  MemLp.coeFn_toLp _

lemma delay_after (x : H d) (s : ℝ≥0) : After s (delay x s) := by
  filter_upwards [delay_ae x s] with z hz
  intro h
  rw [hz,indicator_of_notMem (show z ∉ right d s from not_lt.mpr h)]

lemma delay_sq (x : H d) (s : ℝ≥0) :
    ‖delay x s - x‖ ^ 2 = ∫ z, (right d s)ᶜ.indicator (fun y => x y ^ 2) z ∂base d := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (delay x s) x, delay_ae x s] with z hz hx
  rw [hz,Pi.sub_apply,hx,Real.inner_apply]
  by_cases h : z ∈ right d s
  · simp [h]
  · simp [h,sq]

lemma delay_limit {s : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 s))
    (x : H d) (hx : After s x) : Tendsto (fun n => delay x (u n)) atTop (𝓝 x) := by
  have hv (z : ST d) (hz : z.1 ≤ (s:ℝ) → x z = 0) :
      Tendsto (fun n => (right d (u n))ᶜ.indicator (fun y => x y ^ 2) z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt z.1 (s:ℝ) with h|h
    · apply Eventually.of_forall
      intro n
      by_cases hh : z ∈ right d (u n) <;> simp [hh, hz h]
    · filter_upwards [(NNReal.tendsto_coe.mpr hu).eventually (gt_mem_nhds h)] with n hn
      have he : z ∈ right d (u n) := hn
      simp [he]
  have hi : Integrable (fun z => x z ^ 2) (base d) := (Lp.memLp x).integrable_sq
  have ht : Tendsto (fun n => ‖delay x (u n) - x‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [delay_sq]
    have h := tendsto_integral_of_dominated_convergence (μ:=base d) (f:=fun _ => (0:ℝ))
      (fun z => x z ^ 2)
      (fun n => (hi.indicator (right_meas d (u n)).compl).aestronglyMeasurable) hi
      (fun n => Eventually.of_forall fun z => by
        by_cases he : z ∈ right d (u n)
        · simp [he,sq_nonneg]
        · simp [he,Real.norm_eq_abs])
      (hx.mono hv)
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using ht.sqrt

namespace Family

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Family (H d) P)

lemma future {s : ℝ≥0} (x : H d) (hx : After s x)
    {Z : Ω → ℝ} (hz : Measurable[f.filtration s] Z) : IndepFun Z (f.W x) P := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto s
  have h := (f.W.continuous.tendsto x).comp (delay_limit ht x hx)
  exact independent_limit h (hz.mono (f.filtration.le s) le_rfl)
    (fun n => f.future_gap (hu n) _ (delay_after _ _) hz)

end Family

end NonlinearEW.Canonical
