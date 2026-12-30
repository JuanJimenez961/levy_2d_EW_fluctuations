import NonlinearEW.ThresholdSpatial
import NonlinearEW.OrderedSubcritical
import NonlinearEW.BiasRate

/-! Tightness, escape and the converse for any subcritical Gaussian amplitude. -/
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



variable (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < ∫ x, D.h x)
include hN hα h₂ hβ ht hn hμ

/-- For a positive test, no restriction on the normalization is needed to
characterize convergence to a specified subcritical Gaussian law. -/
theorem gaussian_iff {r : ℝ} (hr : r ∈ Ico 0 critical) :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 (Real.toNNReal (Positive.variance r) * Sharp.variance D)) ↔
    Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 r) :=
  limit_iff hN hα h₂ hβ ht D hn hμ (Ordered.subcritical_laws hN hα h₂ ht)
    (spatial_sublimits hN hα h₂ hβ ht D) hr

theorem unmodified_iff :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 (Sharp.variance D)) ↔
    Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 0) :=
  standard_iff hN hα h₂ hβ ht D hn hμ (Ordered.subcritical_laws hN hα h₂ ht)
    (spatial_sublimits hN hα h₂ hβ ht D)

include hs in
theorem tightness :
    IsTightMeasureSet (range (fun n =>
      (P n).map (Flat.mildObservation D (N n) (α n) (β n)))) ↔
    below (fun n => α n * β n ^ α n / (2 - α n)^2) :=
  tight_iff hN hα h₂ hβ ht D hn hμ (Ordered.subcritical_laws hN hα h₂ ht)
    (spatial_sublimits hN hα h₂ hβ ht D) hs

include hs in
theorem critical_escape (hg : above (fun n => α n * β n ^ α n / (2 - α n)^2))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (P n).real {ω | |Flat.mildObservation D (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0) :=
  escape_mild hN hα h₂ hβ ht hs D hn hμ (Ordered.subcritical_laws hN hα h₂ ht) hg hr

end NonlinearEW.Threshold
