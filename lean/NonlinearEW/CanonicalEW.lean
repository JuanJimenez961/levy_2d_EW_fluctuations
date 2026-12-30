import NonlinearEW.IsoWhite
import NonlinearEW.ThresholdSpatial
import NonlinearEW.StrongSpaceClassical

/-! A common Gaussian white noise for the tested and spatial EW limits. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

open NonlinearEW.White NonlinearEW.StrongSpace NonlinearEW.Sobolev.Multiplier
open scoped Distributions

variable {α β : ℕ → ℝ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
   {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
   {N : (n : ℕ) → Kernel (Ωn n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
   (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
   (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
   (h : Tendsto α atTop (𝓝 2))
   {g₀ : ℝ} (hg : g₀ ∈ Ico 0 Positive.critical)
   (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 g₀))

/-- The same filtered white noise supplies all heat integrals. -/
lemma heat_integral (D : Flat.Probe) :
    (white 2).Integral (deterministic
      (fun y => D.phi ((Transport.coordinates 2).symm y))) (Transport.ew (W 2) D) :=
  Transport.ew_integral (W 2) D

include hN ha hb hβ h hg hl

/-- EW convergence in the integral formulation, including nonzero limiting
couplings. The Gaussian probability space is constructed in this package. -/
theorem tested {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → Flat.Probe) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => Flat.mildObservation (D i) (N n) (α n) (β n))
      atTop (Joint.vector fun i => amplitude g₀ • Transport.ew (W 2) (D i))
      P (probability 2) := by
  have hh := Threshold.joint_mild hN ha hb hβ h D hg hl
  change TendstoInDistribution _ _ (Joint.vector fun i => ew (W 2) g₀ (D i))
    P (probability 2)
  refine (tendstoInDistribution_iff_tendsto_charFun hh.forall_aemeasurable
    (Joint.vector_meas (fun i => ew_meas (W 2) _ _)).aemeasurable).mpr ?_
  intro t
  rw [white_law (W 2) hg D]
  simpa only [Measure.map_id] using hh.tendsto_charFun t

/-- Local convergence in distributions with all smooth cutoff norms.
The spatial field and Borel tests are identified on all finite projections. -/
theorem spatial {ι κ : Type*} [Countable ι] [Countable κ]
    {T : ι → ℝ} {r : ℝ} (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ωn n → DistributionState ι κ r)
      (ν : ProbabilityMeasure (DistributionState ι κ r)),
      (∀ n, DistributionSample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      (∀ {J : Type*} [Fintype J] (c : J → Choice ι κ),
        (ν : Measure (DistributionState ι κ r)).map (Joint.vector (evaluate ∘ c)) =
          (probability 2).map (Joint.vector fun j => ew (W 2) g₀ (probe ht D (c j)))) ∧
      (∀ᵐ v ∂(ν : Measure (DistributionState ι κ r)), ∀ i, ¬ SquareLocal (v.1 i).action) ∧
      TendstoInDistribution X atTop id P (ν : Measure (DistributionState ι κ r)) :=
  distribution_ew hN ha hb hβ h hg hl hr ht D (W 2)

end NonlinearEW.Canonical
