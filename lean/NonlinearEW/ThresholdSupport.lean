import NonlinearEW.ThresholdTight
import NonlinearEW.BiasRate

/-! Positivity of the solution forces a vanishing denominator for any nondegenerate Gaussian limit. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


variable {Ω : Type*} [MeasurableSpace Ω] {α β : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] (D : Flat.Probe)

lemma tested_meas : Measurable (D.fluctuation N α β) := by
  rw [← D.normalization]
  exact D.data.normalized_meas

def law (P : Measure Ω) [IsProbabilityMeasure P] (N : Kernel Ω (Jump 2)) [IsSFiniteKernel N]
    (α β : ℝ) : ProbabilityMeasure ℝ :=
  ⟨P.map (D.fluctuation N α β),
    (Measure.isProbabilityMeasure_map_iff (tested_meas D).aemeasurable).mpr inferInstance⟩

def normal (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v,inferInstance⟩

def target (r : ℝ) := normal (Real.toNNReal (Positive.variance r) * Sharp.variance D)

@[simp]
lemma target_zero : target D 0 = normal (Sharp.variance D) := by
  simp [target]

lemma target_inj (hv : 0 < Sharp.variance D) {r s : ℝ}
    (hr : r ∈ Ico 0 critical) (hs : s ∈ Ico 0 critical)
    (h : target D r = target D s) : r = s := by
  have hx := congrArg (fun ν : ProbabilityMeasure ℝ => ProbabilityTheory.variance
    (id : ℝ → ℝ) (ν : Measure ℝ)) h
  simp only [target,normal,ProbabilityMeasure.coe_mk,variance_id_gaussianReal,
    NNReal.coe_mul,Real.coe_toNNReal _ (Positive.variance_pos hr).le,
    Real.coe_toNNReal _ (Positive.variance_pos hs).le] at hx
  exact Positive.strictMonoOn_variance.injOn hr hs
    (mul_right_cancel₀ (show 0 < (Sharp.variance D:ℝ) from hv).ne' hx)

omit [IsSFiniteKernel N] in
lemma lower_integral (hn : ∀ x, 0 ≤ D.h x) (ω : Ω) :
    -mass D ≤ ∫ x, D.h x * (Profile.flat.full N α β (D.t,x) ω - 1) := by
  by_cases hi : Integrable (fun x => D.h x * (Profile.flat.full N α β (D.t,x) ω - 1))
  · rw [Compensator.mass, ← integral_neg]
    refine integral_mono D.integrable.neg hi ?_
    intro x
    change -D.h x ≤ D.h x * (Profile.flat.full N α β (D.t,x) ω - 1)
    linarith [mul_nonneg (hn x) (Profile.flat.full_nonneg (N:=N) (α:=α) (β:=β) (D.t,x) ω)]
  · rw [integral_undef hi]
    exact neg_nonpos.mpr (mass_nn D hn)

lemma lower_support (hn : ∀ x, 0 ≤ D.h x)
    {ε : ℝ} (he : 0 < ε) (hf : ε ≤ fluctScale α β) :
    (law D P N α β : Measure ℝ) (Iio (-(mass D / ε))) = 0 := by
  rw [law,ProbabilityMeasure.coe_mk,Measure.map_apply (tested_meas D) measurableSet_Iio]
  have h (ω : Ω) : -(mass D / ε) ≤ D.fluctuation N α β ω := by
    calc
      _ ≤ -(mass D / fluctScale α β) :=
        neg_le_neg (div_le_div_of_nonneg_left (mass_nn D hn) he hf)
      _ ≤ _ := by rw [←neg_div]; exact div_le_div_of_nonneg_right
                     (lower_integral D hn ω) (he.le.trans hf)
  rw [show (D.fluctuation N α β ⁻¹' Iio (-(mass D / ε))) = ∅ from
    eq_empty_of_forall_notMem fun ω => not_lt_of_ge (h ω),measure_empty]


variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))


include hα h₂ hβ in
theorem scale_necessary (hn : ∀ x, 0 ≤ D.h x) {v : ℝ≥0} (hv : 0 < v)
    (h : Tendsto (fun n => law D (P n) (N n) (α n) (β n)) atTop (𝓝 (normal v))) :
    Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun n =>
    ha.trans (fluctScale_pos (hα n) (h₂ n) (hβ n))),fun b hb => ?_⟩
  filter_upwards [open_support h (gaussian_left v hv (-(Compensator.mass D/b)))] with n hn'
  by_contra! hc
  exact hn'.ne' (lower_support D hn hb hc)

lemma real_ball (r : ℝ) (n : ℕ) :
    (law D (P n) (N n) (α n) (β n) : Measure ℝ).real (Metric.closedBall 0 r) =
    (P n).real {ω | |D.fluctuation (N n) (α n) (β n) ω| ≤ r} := by
  rw [Measure.real, law, ProbabilityMeasure.coe_mk,
    Measure.map_apply (tested_meas D) Metric.isClosed_closedBall.measurableSet]
  simp [Measure.real,Set.preimage,Metric.mem_closedBall]

end NonlinearEW.Threshold
