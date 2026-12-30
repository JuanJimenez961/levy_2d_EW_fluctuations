import NonlinearEW.StrongSpaceMixed

/-!
# Joint classical distribution-space EW limit for the normalized input and solution
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
open NonlinearEW.Hilbert
variable {q : ℝ}
variable [Countable ι] [Countable κ]
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))

include hN ha hb hβ h hg

/-- At vanishing strength the original normalized stable noise, the
normalized predictable solution at any countable family of positive
times, and the additional bounded integrable observations converge
jointly. The covariance is the Gram matrix of all the noise and heat
kernels with no cross terms suppressed. -/
theorem joint_noise_limit (hq : 3/2 < q) (hr : 0 < r)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω n → JointState ι κ q r) (ν : ProbabilityMeasure (JointState ι κ q r)),
      (∀ n, JointSample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧
      JointLaw hq hr ht D ν ∧
      (∀ {J : Type*} [Fintype J] [DecidableEq J] (c : J → Combined.Choice ι κ),
        (ν : Measure (JointState ι κ q r)).map (Joint.vector (jointRead ∘ c)) =
          multivariateGaussian 0 (Joint.gram fun j => Combined.kernel ht D (c j))) ∧
      (∀ᵐ x ∂(ν : Measure (JointState ι κ q r)), ∀ i, ¬ SquareLocal (x.2.1 i).action) ∧
      TendstoInDistribution X atTop id P (ν : Measure (JointState ι κ q r)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := Combined.joint_limit hN ha hb hβ h hg hq hr ht D
  have hl : JointLaw hq hr ht D (ν.map (jointHomeomorph hq hr)) := by
    rw [JointLaw,law_equiv]
    exact hν
  exact ⟨_,_,fun n => joint_sample hr (hX n) (hN n) (ha n),hl,fun {_} _ _ c => hl.gaussian c,
    hl.endpoint,weak_equiv (jointHomeomorph hq hr) hlim⟩

/-- A common white noise drives the input and the entire joint spatial
limit, tested against arbitrary finite families with repetition. -/
theorem joint_noise_ew (hq : 3/2 < q) (hr : 0 < r)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → JointState ι κ q r) (ν : ProbabilityMeasure (JointState ι κ q r)),
      (∀ n, JointSample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧
      JointLaw hq hr ht D ν ∧
      (∀ {J : Type*} [Fintype J] (c : J → Combined.Choice ι κ),
        (ν : Measure (JointState ι κ q r)).map (Joint.vector (jointRead ∘ c)) =
          P'.map (Joint.vector fun j => Transport.white W (Combined.kernel ht D (c j)))) ∧
      (∀ᵐ x ∂(ν : Measure (JointState ι κ q r)), ∀ i, ¬ SquareLocal (x.2.1 i).action) ∧
      TendstoInDistribution X atTop id P (ν : Measure (JointState ι κ q r)) := by
  obtain ⟨X,ν,hX,hν,_,he,hlim⟩ := joint_noise_limit.{u,w,_,0} hN ha hb hβ h hg hq hr ht D
  exact ⟨X,ν,hX,hν,fun {_} _ c => hν.white W c,he,hlim⟩

end NonlinearEW.StrongSpace
