import NonlinearEW.FlatCaseSolution
import NonlinearEW.Companion
import NonlinearEW.StrongSpaceDriven
import NonlinearEW.PositiveExample

/-! Planar EW convergence from the coupling and index alone, for flat initial data. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.FlatCase

open NonlinearEW.White NonlinearEW.StrongSpace NonlinearEW.Sobolev.Multiplier
open scoped Distributions

/-- EW evaluated at the time and test stored in D. -/
def V (g : ℝ) (D : Flat.Probe) (ω : Canonical.Ω 2) :=
  Positive.sigma g * Transport.ew (Canonical.W 2) D ω

/-- The variance used for the characteristic function follows from the integral. -/
theorem V_law (g : ℝ) (D : Flat.Probe) :
    HasLaw (V g D)
      (gaussianReal 0 ((Positive.sigma g ^ 2).toNNReal * Sharp.variance D))
        (Canonical.probability 2) := by
  have ht : HasLaw (Transport.ew (Canonical.W 2) D)
      (gaussianReal 0 (Sharp.variance D)) (Canonical.probability 2) :=
    ⟨(Transport.white_meas (Canonical.W 2) D.data.o.asTest).aemeasurable,
      Transport.white_law (Canonical.W 2) (Transport.future_flat D)⟩
  have hs := gaussianReal_const_mul ht (Positive.sigma g)
  have he : (⟨Positive.sigma g ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      (Positive.sigma g ^ 2).toNNReal := by
    ext
    exact (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [mul_zero] at hs
  rw [←he]
  exact hs

variable {α β : ℕ → ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) {g : ℝ} (hg : g ∈ Ico 0 Positive.critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g))

include ha hb hβ h hg

/-- A positive test characterizes the slope of the coupling. This equivalence
requires no separate hypothesis about the size of the fluctuation scale. -/
theorem ew_iff (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hm : 0 < ∫ x, D.h x) :
    TendstoInDistribution (fun n => observed (α n) (β n) D) atTop (V g D)
      (fun n => P (α n)) (Canonical.probability 2) ↔
    Tendsto (fun n => β n / (2-α n)) atTop (𝓝 (Real.sqrt (g/2))) := by
  rw [←Positive.coupling_gaussian_iff (fun n => poisson (α n)) ha hb h D hn hm hβ hg]
  constructor
  · intro ht
    refine (tendstoInDistribution_iff_tendsto_charFun ht.forall_aemeasurable
      aemeasurable_id).mpr ?_
    intro t
    have h' := ht.tendsto_charFun t
    rw [(V_law g D).map_eq] at h'
    rw [Measure.map_id]
    exact h'
  · intro ht
    refine (tendstoInDistribution_iff_tendsto_charFun ht.forall_aemeasurable
      (V_law g D).aemeasurable).mpr ?_
    intro t
    rw [(V_law g D).map_eq]
    have h' := ht.tendsto_charFun t
    rw [Measure.map_id] at h'
    exact h'

include hl

/-- Joint fluctuations against bounded integrable Borel tests, of either
sign. Both driving probability spaces have been constructed. -/
theorem tested {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → Flat.Probe) :
    TendstoInDistribution (fun n => Joint.vector fun i => observed (α n) (β n) (D i))
      atTop (Joint.vector fun i => V g (D i)) (fun n => P (α n)) (Canonical.probability 2) :=
  Canonical.tested (fun n => poisson (α n)) ha hb hβ h hg hl D

/-- Companion Theorem 1.1. The EW field is realized on the constructed
Gaussian space. For each fixed test its evaluation agrees there almost
surely with the heat integral. The unscaled point limit is a separate law. -/
theorem main {ι κ : Type*} [Countable ι] [Countable κ]
    {T : ι → ℝ} {r : ℝ} (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    (∃ (X : (n : ℕ) → Ω (α n) → DistributionState ι κ r)
       (Y : Canonical.Ω 2 → DistributionState ι κ r),
      (∀ n, DistributionSample (N (α n)) (P (α n)) (α n) (β n) ht D (X n)) ∧
      Measurable Y ∧
      (∀ c, evaluate c ∘ Y =ᵐ[Canonical.probability 2] V g (probe ht D c)) ∧
      (∀ᵐ ω ∂Canonical.probability 2, ∀ i, ¬ SquareLocal ((Y ω).1 i).action) ∧
      TendstoInDistribution X atTop Y (fun n => P (α n)) (Canonical.probability 2)) ∧
    (∀ (t : ℝ≥0), 0 < t → ∀ x : Space 2,
      TendstoInDistribution (fun n => u (α n) (β n) t x) atTop
        (Thinning.lognormal g) (fun n => P (α n)) (gaussianReal 0 1)) := by
  have hN := fun n => poisson (α n)
  refine ⟨distribution_driven hN ha hb hβ h hg hl hr ht D (Canonical.W 2), ?_⟩
  intro t ht x
  exact Ordered.mild_point hN ha hb hβ h hl hg t ht x

end NonlinearEW.FlatCase
