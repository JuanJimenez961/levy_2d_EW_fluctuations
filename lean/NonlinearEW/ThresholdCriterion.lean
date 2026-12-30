import NonlinearEW.ThresholdLaws

/-! Tightness and identification of the coupling from subcritical spatial and pointwise laws. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


open NonlinearEW.Thinning
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))


variable (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < Compensator.mass D)
    (hc : subcriticalLaws P N α)
    (hl : sublimits D (fun n => g (α n) (strength (α n) (β n)))
      (fun n => law D (P n) (N n) (α n) (β n)))

include hN hα h₂ hβ ht hs hc hn hμ in
lemma escape_mild (hg : above (fun n => g (α n) (strength (α n) (β n))))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (P n).real {ω | |Flat.mildObservation D (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0) := by
  refine (escape_of_laws hN hα h₂ hβ ht hs hc hg D hn hμ hr).congr ?_
  intro n
  apply measureReal_congr
  filter_upwards [Flat.tested_mild_eq D (hN n) (hα n) (hβ n).le] with ω he
  simp only [he]

include hN hα h₂ hβ ht hc hn hμ hl

lemma tight_iff (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0)) :
    IsTightMeasureSet (range (fun n =>
      (P n).map (Flat.mildObservation D (N n) (α n) (β n)))) ↔
    below (fun n => g (α n) (strength (α n) (β n))) := by
  rw [law_mild_range D hN hα hβ]
  exact ⟨below_of_tight hN hα h₂ hβ ht D hn hμ hc hs,
    tight_below (fun n => (g_pos (h₂ n) (strength_pos (hα n) (hβ n))).le) hl⟩

lemma limit_iff {r : ℝ} (hr : r ∈ Ico 0 critical) :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 (Real.toNNReal (Positive.variance r) * Sharp.variance D)) ↔
    Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 r) := by
  rw [← law_mild_iff hN hα hβ]
  have hv := Sharp.variance_positive D hμ
  constructor
  · intro h
    have hv' := mul_pos (Real.toNNReal_pos.mpr (Positive.variance_pos hr)) hv
    have hs := scale_necessary D hα h₂ hβ hn hv' h
    have hb := below_of_tight hN hα h₂ hβ ht D hn hμ hc hs (tight_of_law h)
    exact parameter_unique hv (fun n => (g_pos (h₂ n) (strength_pos (hα n) (hβ n))).le)
      hl hb hr h
  · intro h
    exact hl id tendsto_id r hr h

lemma standard_iff :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 (Sharp.variance D)) ↔
    Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0) := by
  simpa only [Positive.variance_zero,Real.toNNReal_one,one_mul] using
    limit_iff hN hα h₂ hβ ht D hn hμ hc hl (show (0:ℝ) ∈ Ico 0 critical from
      ⟨le_rfl,critical_pos⟩)

end NonlinearEW.Threshold
