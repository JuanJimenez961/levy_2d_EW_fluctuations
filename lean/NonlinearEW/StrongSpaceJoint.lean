import NonlinearEW.StrongSpaceWhite
import NonlinearEW.PositiveLimit

/-!
# Joint Sobolev convergence for the entire subcritical interval
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
variable [Countable ι] [Countable κ]
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

/-- The normalized predictable spatial fields and bounded measurable
integrable observations converge jointly, even for countable families.
The state space uses the actual local negative Bessel potential topology. -/
theorem joint_limit (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ r)) :=
  joint_of_probes hN ha hb hβ h hg₀ hg hr ht D
    fun {_} _ _ B => Positive.joint_limit B hN ha hb hβ h hg₀ hg

/-- One white-noise representation simultaneously identifies all
finite lists of smooth field tests and additional measurable probes. -/
theorem joint_convergence (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧
      (∀ {J : Type*} [Fintype J] (c : J → Choice ι κ),
        (ν : Measure (State ι κ r)).map (Joint.vector (read ∘ c)) =
          P'.map (Joint.vector fun j => ew W g₀ (probe ht D (c j)))) ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ r)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := joint_limit hN ha hb hβ h hg₀ hg hr ht D
  exact ⟨X,ν,hX,hν,fun {_} _ c => hν.white W hg₀ c,hlim⟩

end NonlinearEW.StrongSpace
