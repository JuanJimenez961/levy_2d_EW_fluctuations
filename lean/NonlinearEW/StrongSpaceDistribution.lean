import NonlinearEW.StrongSpaceAllCutoffs

/-!
# Joint states with the all-cutoff distribution topology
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

/-- Fields at the selected times and the separate Borel observations.
The topology uses all smooth compact localizations of the distributions. -/
abbrev DistributionState (ι κ : Type*) (r : ℝ) :=
  (ι → LocalDistribution Space2 (-r)) × (κ → ℝ)

scoped instance distributionMeasurable (ι κ : Type*) (r : ℝ) :
    MeasurableSpace (DistributionState ι κ r) := borel _

scoped instance distributionBorel (ι κ : Type*) (r : ℝ) :
    BorelSpace (DistributionState ι κ r) := ⟨rfl⟩

def distributions (hr : 0 ≤ r) : State ι κ r ≃ₜ DistributionState ι κ r :=
  (Homeomorph.piCongrRight (fun _ : ι => LocalDistribution.homeomorph hr)).prodCongr
    (Homeomorph.refl (κ → ℝ))

lemma distributions_section (hr : 0 ≤ r) (x : State ι κ r) (i : ι) (φ : Cutoff Space2) :
    ((distributions hr x).1 i).sectionAt φ = localize hr φ (x.1 i) :=
  LocalDistribution.sectionAt_fromWindows _ _ _

lemma distributions_action (hr : 0 ≤ r) (x : State ι κ r) (i : ι) :
    ((distributions hr x).1 i).action = distribution (x.1 i) := rfl

def evaluate : Choice ι κ → DistributionState ι κ r → ℝ
  | .inl (i,ψ), x => ((x.1 i).action (smoothTest ψ)).re
  | .inr k, x => x.2 k

lemma evaluate_distributions (hr : 0 ≤ r) (c : Choice ι κ) :
    evaluate c ∘ distributions hr = read c := by
  funext x
  rcases c with ⟨i,ψ⟩|k
  · exact congrArg Complex.re (distribution_compact _ ψ)
  · rfl

lemma continuous_evaluate (hr : 0 ≤ r) (c : Choice ι κ) : Continuous (evaluate (r:=r) c) := by
  have h := continuous_read c (r:=r)
  rw [←evaluate_distributions hr] at h
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using
    h.comp (distributions (ι:=ι) (κ:=κ) hr).symm.continuous

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Kernel Ω Profile.Z} {α β : ℝ}

structure DistributionSample (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β : ℝ)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) (X : Ω → DistributionState ι κ r) : Prop where
  meas : Measurable X
  fields : ∀ᵐ ω ∂P, ∀ i φ, Represents (spatial φ (mild N α β (ht i) ω))
    (((X ω).1 i).sectionAt φ)
  tests : ∀ᵐ ω ∂P, ∀ k, (X ω).2 k = Flat.mildObservation (D k) N α β ω

lemma Sample.distribution_sample [Countable ι] [Countable κ] (hr : 0 ≤ r)
    {ht : ∀ i, 0 < T i} {X : Ω → State ι κ r} (hX : Sample N P α β ht D X) :
    DistributionSample N P α β ht D (distributions hr ∘ X) := by
  refine ⟨(distributions hr).continuous.measurable.comp hX.meas,?_,ae_all_iff.mpr hX.tests⟩
  filter_upwards [ae_all_iff.mpr fun i => all_cutoffs hr (hX.field i)] with ω hω
  intro i φ
  rw [comp_apply,distributions_section]
  exact hω i φ

end NonlinearEW.StrongSpace
