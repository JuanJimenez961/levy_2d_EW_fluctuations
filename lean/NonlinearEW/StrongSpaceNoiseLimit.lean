import NonlinearEW.StrongSpaceNoise

/-!
# Distributional convergence of the stable noise on the full space-time domain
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

section Equivalence
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

lemma weak_equiv (e : E ≃ₜ F) {X : (n : ℕ) → Ω n → E} {ν : ProbabilityMeasure E}
    (h : TendstoInDistribution X atTop id P (ν : Measure E)) :
    TendstoInDistribution (fun n => e ∘ X n) atTop id P (ν.map e : Measure F) := by
  have hh := h.continuous_comp e.continuous
  refine ⟨hh.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [comp_id,ProbabilityMeasure.toMeasure_map,Measure.map_id] using! hh.tendsto

lemma law_equiv (e : E ≃ₜ F) (ν : ProbabilityMeasure E) :
    (ν.map e : Measure F).map e.symm = ν := by
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map e.symm.measurable e.measurable]
  simp

end Equivalence

def NoiseLaw (hq : 3/2 < q) (ν : Measure (NoiseState q)) :=
  FamilyLaw (fun j => noiseInput hq (window Space3 j))
    ((ν.map (noiseHomeomorph hq).symm).map Subtype.val)

lemma NoiseLaw.white {hq : 3/2 < q} {ν : Measure (NoiseState q)} [IsFiniteMeasure ν]
    (hν : NoiseLaw hq ν) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal)
    {J : Type*} [Fintype J] (ψ : J → CompactTest Space3) :
    ν.map (Joint.vector fun j => noiseRead (ψ j)) =
      P'.map (Joint.vector fun j => Transport.white W (noiseTest (ψ j))) := by
  have hh := local_noise_white hq (ν:=ν.map (noiseHomeomorph hq).symm) hν ψ W
  rw [Measure.map_map (Joint.vector_meas fun j => ((ψ j).continuous_realPair _).measurable)
    (noiseHomeomorph hq).symm.measurable] at hh
  rw [←hh]
  congr 1
  funext x
  ext j
  change noiseRead (ψ j) x = (ψ j).realPair (-q) ((noiseHomeomorph hq).symm x)
  rw [←noiseRead_eq hq,comp_apply,Homeomorph.apply_symm_apply]

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
  (h : Tendsto α atTop (𝓝 2))

include hN ha hb h

/-- The half-space input is extended by zero to negative times. The
random distributions converge in the topology of all H⁻ᑫ cutoffs. -/
theorem noise_distribution_limit (hq : 3/2 < q) :
    ∃ (X : (n : ℕ) → Ω n → NoiseState q) (ν : ProbabilityMeasure (NoiseState q)),
      (∀ n, NoiseSample (N n) (P n) (α n) hq (X n)) ∧ NoiseLaw hq ν ∧
      TendstoInDistribution X atTop id P (ν : Measure (NoiseState q)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_noise_limit hq hN ha hb h
  refine ⟨_,_,fun n => noise_sample hq (hN n) (ha n) (fun j => hX j n),?_,
    weak_equiv (noiseHomeomorph hq) hlim⟩
  rw [NoiseLaw,law_equiv]
  exact hν

theorem noise_distribution_white (hq : 3/2 < q) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → NoiseState q) (ν : ProbabilityMeasure (NoiseState q)),
      (∀ n, NoiseSample (N n) (P n) (α n) hq (X n)) ∧ NoiseLaw hq ν ∧
      (∀ {J : Type*} [Fintype J] (ψ : J → CompactTest Space3),
        (ν : Measure (NoiseState q)).map (Joint.vector fun j => noiseRead (ψ j)) =
          P'.map (Joint.vector fun j => Transport.white W (noiseTest (ψ j)))) ∧
      TendstoInDistribution X atTop id P (ν : Measure (NoiseState q)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := noise_distribution_limit hN ha hb h hq
  exact ⟨X,ν,hX,hν,fun {_} _ ψ => hν.white W ψ,hlim⟩

end NonlinearEW.StrongSpace
