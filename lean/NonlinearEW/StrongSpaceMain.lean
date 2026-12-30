import NonlinearEW.StrongSpaceEndpoint
import NonlinearEW.StrongSpaceJoint

/-!
# The full spatial conclusion of the subcritical EW theorem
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

/-- Joint spatial EW convergence and almost-sure endpoint exclusion.
The endpoint assertion holds simultaneously for every time in the
chosen countable family. -/
theorem spatial_limit (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧
      (∀ᵐ v ∂(ν : Measure (State ι κ r)), ∀ i, ¬ LocalL2 (v.1 i)) ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ r)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := joint_limit hN ha hb hβ h hg₀ hg hr ht D
  exact ⟨X,ν,hX,hν,hν.not_localL2 hg₀,hlim⟩

/-- The same result with a common white-noise realization of every
finite family of smooth distributional tests and bounded Borel probes. -/
theorem spatial_ew (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧
      (∀ {J : Type*} [Fintype J] (c : J → Choice ι κ),
        (ν : Measure (State ι κ r)).map (Joint.vector (read ∘ c)) =
          P'.map (Joint.vector fun j => ew W g₀ (probe ht D (c j)))) ∧
      (∀ᵐ v ∂(ν : Measure (State ι κ r)), ∀ i, ¬ LocalL2 (v.1 i)) ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ r)) := by
  obtain ⟨X,ν,hX,hν,he,hlim⟩ := spatial_limit hN ha hb hβ h hg₀ hg hr ht D
  exact ⟨X,ν,hX,hν,fun {_} _ c => hν.white W hg₀ c,he,hlim⟩

end NonlinearEW.StrongSpace
