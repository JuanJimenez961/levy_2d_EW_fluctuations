import NonlinearEW.StrongSpaceReconstruct
import NonlinearEW.StrongSpaceUnique

/-!
# Distribution-valued solutions on the given white-noise space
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

section Noise
variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
  (h : Tendsto α atTop (𝓝 2))

include hN ha hb h

/-- The normalized Poisson input converges to a version of the specified
white noise as a random element of the local Sobolev space. -/
theorem noise_driven (hq : 3/2 < q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → NoiseState q) (Y : Ω' → NoiseState q),
      (∀ n, NoiseSample (N n) (P n) (α n) hq (X n)) ∧ Measurable Y ∧
      (∀ ψ, noiseRead ψ ∘ Y =ᵐ[P'] Transport.white W (noiseTest ψ)) ∧
      TendstoInDistribution X atTop Y P P' := by
  let := noise_polish hq
  obtain ⟨X,ν,hX,_,hw,hlim⟩ := noise_distribution_white hN ha hb h hq W
  obtain ⟨Y,hm,he,hY⟩ := realize (ν:=ν) (P':=P') noiseRead (noiseRead_continuous hq)
    noiseRead_ext (fun ψ => Transport.white W (noiseTest ψ))
    (fun _ => Transport.white_meas W _) hw
  exact ⟨X,Y,hX,hm,hY,weak_of_law hlim hm he⟩

end Noise

variable [Countable ι] [Countable κ]

section Spatial
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

/-- A single random distribution at each specified time realizes all
the mild heat-kernel projections on the chosen white-noise space. -/
theorem distribution_driven (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → DistributionState ι κ r) (Y : Ω' → DistributionState ι κ r),
      (∀ n, DistributionSample (N n) (P n) (α n) (β n) ht D (X n)) ∧ Measurable Y ∧
      (∀ c, evaluate c ∘ Y =ᵐ[P'] ew W g₀ (probe ht D c)) ∧
      (∀ᵐ ω ∂P', ∀ i, ¬ SquareLocal ((Y ω).1 i).action) ∧
      TendstoInDistribution X atTop Y P P' := by
  let := distribution_polish (ι:=ι) (κ:=κ) hr.le
  obtain ⟨X,ν,hX,hw,he,hlim⟩ := distribution_ew hN ha hb hβ h hg₀ hg hr ht D W
  obtain ⟨Y,hm,hl,hY⟩ := realize (ν:=ν) (P':=P') evaluate (continuous_evaluate hr.le)
    (evaluate_ext hr.le) (fun c => ew W g₀ (probe ht D c))
    (fun _ => ew_meas W _ _) hw
  rw [←hl] at he
  exact ⟨X,Y,hX,hm,hY,ae_of_ae_map hm.aemeasurable he,weak_of_law hlim hm hl⟩

end Spatial

section Joint
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))

include hN ha hb hβ h hg

/-- At vanishing strength the joint limit, including the normalized
Poisson input, can be realized on the given white-noise space.
All noise and solution projections use exactly the same isonormal family. -/
theorem joint_driven (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i)
    (D : κ → Flat.Probe) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → JointState ι κ q r) (Y : Ω' → JointState ι κ q r),
      (∀ n, JointSample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧ Measurable Y ∧
      (∀ c, jointRead c ∘ Y =ᵐ[P'] Transport.white W (Combined.kernel ht D c)) ∧
      (∀ᵐ ω ∂P', ∀ i, ¬ SquareLocal ((Y ω).2.1 i).action) ∧
      TendstoInDistribution X atTop Y P P' := by
  let := joint_polish (ι:=ι) (κ:=κ) hq hr
  obtain ⟨X,ν,hX,_,hw,he,hlim⟩ := joint_noise_ew hN ha hb hβ h hg hq hr ht D W
  obtain ⟨Y,hm,hl,hY⟩ := realize (ν:=ν) (P':=P') jointRead (continuous_jointRead hq hr)
    (jointRead_ext hr.le) (fun c => Transport.white W (Combined.kernel ht D c))
    (fun _ => Transport.white_meas W _) hw
  rw [←hl] at he
  exact ⟨X,Y,hX,hm,hY,ae_of_ae_map hm.aemeasurable he,weak_of_law hlim hm hl⟩

end Joint

end NonlinearEW.StrongSpace
