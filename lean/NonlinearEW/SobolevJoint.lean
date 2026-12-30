import NonlinearEW.SobolevCombined

/-!
# One white noise for the entire joint limit

Choose any finite list of compact noise tests, compact field tests at
the specified times, and bounded integrable Borel probes. Repetitions
are allowed. Their joint law in the limiting state is the law of the
corresponding integrals against one isonormal white noise.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Combined
open NonlinearEW.White NonlinearEW.Hilbert NonlinearEW.Sobolev.Planar

variable {ι κ : Type*} {q r : ℝ}
  {T : ι → ℝ} {D : κ → Flat.Probe}

abbrev Choice (ι κ : Type*) :=
  CompactTest Space3 ⊕ (ι × CompactTest Space2) ⊕ κ

def index : Choice ι κ → Index ι κ
  | .inl ψ => .inl ψ.level
  | .inr (.inl (i,ψ)) => .inr (.inl (i,ψ.level))
  | .inr (.inr k) => .inr (.inr k)

def functional (q r : ℝ) : (c : Choice ι κ) → (fiber q r (index c)).carrier →L[ℝ] ℝ
  | .inl ψ => realTest (-q) ψ.val
  | .inr (.inl (_,ψ)) => realTest (-r) ψ.val
  | .inr (.inr _) => ContinuousLinearMap.id ℝ ℝ

def read : Choice ι κ → State ι κ q r → ℝ
  | .inl ψ, v => ψ.realPair (-q) v.1
  | .inr (.inl (i,ψ)), v => ψ.realPair (-r) (v.2.1 i)
  | .inr (.inr k), v => v.2.2 k

lemma read_eq (c : Choice ι κ) (v : State ι κ q r) :
    read c v = functional q r c (unpack v (index c)) := by
  rcases c with ψ|⟨i,ψ⟩|k <;> rfl

def kernel (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) : Choice ι κ → Test 2
  | .inl ψ => noiseTest ψ
  | .inr (.inl (i,ψ)) => (ψ.probe (ht i)).data.o.asTest
  | .inr (.inr k) => (D k).data.o.asTest

lemma projection_eq (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (c : Choice ι κ) :
    (kernels hq hr ht D (index c)).project (functional q r c) = kernel ht D c := by
  rcases c with ψ|⟨i,ψ⟩|k
  · exact noiseTest_eq hq ψ
  · exact heat_projection hr (ht i) ψ
  · rfl

lemma kernel_future (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) (c : Choice ι κ) :
    Transport.future (kernel ht D c) := by
  rcases c with ψ|⟨i,ψ⟩|k
  · intro z hz
    simp [kernel,not_lt.mpr hz]
  · exact Transport.future_flat _
  · exact Transport.future_flat _

variable [Countable ι] [Countable κ]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ : LevyIntegration.Noise 2 P'}

lemma LimitLaw.white {hq : 3/2 < q} {hr : 0 < r} {ht : ∀ i, 0 < T i}
    {ν : Measure (State ι κ q r)} [IsFiniteMeasure ν] (hν : LimitLaw hq hr ht D ν)
    (W : ξ.Isonormal) {J : Type*} [Fintype J] (c : J → Choice ι κ) :
    ν.map (Joint.vector fun j => read (c j)) =
      P'.map (Joint.vector fun j => Transport.white W (kernel ht D (c j))) := by
  unfold LimitLaw at hν
  have h₁ := hν.white_projection (fun j => index (c j)) (fun j => functional q r (c j)) W
    (fun j => by rw [projection_eq]; exact kernel_future _ _ _)
  have hm (j : J) : Measurable (fun x : Ambient ι κ q r =>
      functional q r (c j) (x (index (c j)))) :=
    (functional q r (c j)).continuous.measurable.comp (measurable_pi_apply _)
  rw [Measure.map_map (Joint.vector_meas hm) continuous_unpack.measurable] at h₁
  simp_rw [projection_eq] at h₁
  have he (j) : read (c j) (q:=q) (r:=r) = fun v => functional q r (c j) (unpack v (index (c j))) :=
    funext (read_eq _)
  simp_rw [he]
  exact h₁

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Profile.Z)} [∀ n, IsSFiniteKernel (N n)]

  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include hN ha h₂ hβ h hg

/-- Simultaneous convergence with one white noise for arbitrary countable
families of positive times and bounded integrable measurable tests. -/
theorem joint_convergence (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → State ι κ q r) (ν : ProbabilityMeasure (State ι κ q r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧
      LimitLaw hq hr ht D ν ∧
      (∀ {J : Type*} [Fintype J] (c : J → Choice ι κ),
        (ν : Measure (State ι κ q r)).map (Joint.vector fun j => read (c j)) =
          P'.map (Joint.vector fun j => Transport.white W (kernel ht D (c j)))) ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ q r)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := joint_limit hN ha h₂ hβ h hg hq hr ht D
  exact ⟨X,ν,hX,hν,fun {_} _ c => hν.white W c,hlim⟩

end Combined
end NonlinearEW.Sobolev
