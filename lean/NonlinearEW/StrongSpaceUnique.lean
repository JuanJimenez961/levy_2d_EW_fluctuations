import NonlinearEW.StrongSpaceJointNoise

/-!
# Uniqueness from finite projections in the all-cutoff distribution topology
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

lemma noiseRead_ext (x y : NoiseState q)
    (h : ∀ ψ, noiseRead ψ x = noiseRead ψ y) : x = y := by
  apply LocalDistribution.ext_action
  ext ψ
  apply Complex.ext
  · exact h (compact ψ)
  · have he : (x.action (Complex.I • ψ)).re = (y.action (Complex.I • ψ)).re :=
      h (compact (Complex.I • ψ))
    simpa using he

lemma evaluate_ext (hr : 0 ≤ r) (x y : DistributionState ι κ r)
    (h : ∀ c, evaluate c x = evaluate c y) : x = y := by
  apply (distributions hr).symm.injective
  apply read_ext
  intro c
  rw [←evaluate_distributions hr,comp_apply,comp_apply,Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]
  exact h c

lemma jointRead_ext (hr : 0 ≤ r) (x y : JointState ι κ q r)
    (h : ∀ c, jointRead c x = jointRead c y) : x = y := by
  exact Prod.ext (noiseRead_ext _ _ fun ψ => h (.inl ψ))
    (evaluate_ext hr _ _ fun c => h (.inr c))

lemma noise_polish (hq : 3/2 < q) : PolishSpace (NoiseState q) := by
  let : PolishSpace (Local Space3 (-q)) := (localSet_closed _).polishSpace
  exact (noiseHomeomorph hq).symm.isClosedEmbedding.polishSpace

lemma noise_measure_ext (hq : 3/2 < q) {μ ν : Measure (NoiseState q)} [IsFiniteMeasure μ]
    (h : ∀ {J : Type} [Fintype J] (ψ : J → CompactTest Space3),
      μ.map (Joint.vector (noiseRead ∘ ψ)) = ν.map (Joint.vector (noiseRead ∘ ψ))) : μ = ν := by
  let := noise_polish hq
  exact measure_ext noiseRead (noiseRead_continuous hq) noiseRead_ext h

lemma NoiseLaw.unique {hq : 3/2 < q} {μ ν : Measure (NoiseState q)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : NoiseLaw hq μ) (hν : NoiseLaw hq ν) :
    μ = ν := by
  apply (noiseHomeomorph hq).symm.measurableEmbedding.map_injective
  apply (MeasurableEmbedding.subtype_coe (localSet_closed _).measurableSet).map_injective
  exact FamilyLaw.unique hμ hν

variable [Countable ι] [Countable κ]

lemma distribution_polish (hr : 0 ≤ r) : PolishSpace (DistributionState ι κ r) := by
  let : PolishSpace (Local Space2 (-r)) := (localSet_closed _).polishSpace
  exact (distributions hr).symm.isClosedEmbedding.polishSpace

lemma joint_polish (hq : 3/2 < q) (hr : 0 < r) : PolishSpace (JointState ι κ q r) := by
  let := noise_polish hq
  let := distribution_polish (ι:=ι) (κ:=κ) hr.le
  unfold JointState
  infer_instance

/-- On any countable collections of times and additional observations,
agreement on every finite family of compact smooth test evaluations and
scalar coordinates determines the full distribution-valued law. -/
theorem distribution_measure_ext (hr : 0 ≤ r) {μ ν : Measure (DistributionState ι κ r)}
    [IsFiniteMeasure μ] (h : ∀ {J : Type (max u w)} [Fintype J] (c : J → Choice ι κ),
      μ.map (Joint.vector (evaluate ∘ c)) = ν.map (Joint.vector (evaluate ∘ c))) : μ = ν := by
  let := distribution_polish (ι:=ι) (κ:=κ) hr
  exact measure_ext evaluate (continuous_evaluate hr) (evaluate_ext hr) h

theorem joint_measure_ext (hq : 3/2 < q) (hr : 0 < r)
    {μ ν : Measure (JointState ι κ q r)} [IsFiniteMeasure μ]
    (h : ∀ {J : Type (max u w)} [Fintype J] (c : J → Combined.Choice ι κ),
      μ.map (Joint.vector (jointRead ∘ c)) = ν.map (Joint.vector (jointRead ∘ c))) : μ = ν := by
  let := joint_polish (ι:=ι) (κ:=κ) hq hr
  exact measure_ext jointRead (continuous_jointRead hq hr) (jointRead_ext hr.le) h

lemma JointLaw.unique {hq : 3/2 < q} {hr : 0 < r} {ht : ∀ i, 0 < T i}
    {μ ν : Measure (JointState ι κ q r)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : JointLaw hq hr ht D μ) (hν : JointLaw hq hr ht D ν) : μ = ν := by
  classical
  exact joint_measure_ext hq hr (fun {_} _ c => (hμ.gaussian c).trans (hν.gaussian c).symm)

end NonlinearEW.StrongSpace
