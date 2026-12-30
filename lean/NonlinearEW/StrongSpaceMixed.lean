import NonlinearEW.StrongSpaceNoiseLimit

/-!
# Joint distribution-valued noise, nonlinear field and probe states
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

abbrev JointState (ι κ : Type*) (q r : ℝ) := NoiseState q × DistributionState ι κ r

scoped instance jointMeasurable (ι κ : Type*) (q r : ℝ) :
    MeasurableSpace (JointState ι κ q r) := borel _
scoped instance jointBorel (ι κ : Type*) (q r : ℝ) : BorelSpace (JointState ι κ q r) := ⟨rfl⟩

def jointHomeomorph (hq : 3/2 < q) (hr : 0 < r) :
    Combined.State ι κ q r ≃ₜ JointState ι κ q r :=
  (noiseHomeomorph hq).prodCongr (distributions hr.le)

def jointRead : Combined.Choice ι κ → JointState ι κ q r → ℝ
  | .inl ψ, x => noiseRead ψ x.1
  | .inr c, x => evaluate c x.2

lemma jointRead_eq (hq : 3/2 < q) (hr : 0 < r) (c : Combined.Choice ι κ) :
    jointRead c ∘ jointHomeomorph hq hr = Combined.read c := by
  funext x
  rcases c with ψ|⟨i,ψ⟩|k
  · exact congrFun (noiseRead_eq hq ψ) x.1
  · exact congrFun (evaluate_distributions hr.le (.inl (i,ψ))) x.2
  · rfl

lemma continuous_jointRead (hq : 3/2 < q) (hr : 0 < r) (c : Combined.Choice ι κ) :
    Continuous (jointRead (q:=q) (r:=r) c) := by
  rcases c with ψ|c
  · exact (noiseRead_continuous hq ψ).comp continuous_fst
  · exact (continuous_evaluate hr.le c).comp continuous_snd

variable [Countable ι] [Countable κ]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β t : ℝ}

structure JointSample (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β : ℝ)
    (hq : 3/2 < q) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (X : Ω → JointState ι κ q r) : Prop where
  meas : Measurable X
  noise : NoiseSample N P α hq (Prod.fst ∘ X)
  solution : DistributionSample N P α β ht D (Prod.snd ∘ X)

lemma joint_sample {hq : 3/2 < q} (hr : 0 < r) {ht : ∀ i, 0 < T i}
    {X : Ω → Combined.State ι κ q r} (hX : Combined.Sample N P α β hq ht D X)
    (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) :
    JointSample N P α β hq ht D (jointHomeomorph hq hr ∘ X) := by
  have hh : Sample N P α β ht D (Prod.snd ∘ X) := ⟨hX.meas.snd,hX.field,hX.probe⟩
  exact ⟨(jointHomeomorph hq hr).measurable.comp hX.meas,
    noise_sample hq hN ha (X:=Prod.fst ∘ X) hX.noise,hh.distribution_sample hr.le⟩
end

variable {hq : 3/2 < q} {hr : 0 < r} {ht : ∀ i, 0 < T i}

lemma combined_gaussian {ν : Measure (Combined.State ι κ q r)} [IsFiniteMeasure ν]
    (hν : Combined.LimitLaw hq hr ht D ν) {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → Combined.Choice ι κ) :
    ν.map (Joint.vector fun j => Combined.read (c j)) =
      multivariateGaussian 0 (Joint.gram fun j => Combined.kernel ht D (c j)) := by
  unfold Combined.LimitLaw at hν
  have h₁ := hν.joint_projection (fun j => Combined.index (c j))
    (fun j => Combined.functional q r (c j))
  have hm (j : J) : Measurable (fun x : Combined.Ambient ι κ q r =>
      Combined.functional q r (c j) (x (Combined.index (c j)))) :=
    (Combined.functional q r (c j)).continuous.measurable.comp (measurable_pi_apply _)
  rw [Measure.map_map (Joint.vector_meas hm) Combined.continuous_unpack.measurable] at h₁
  simp_rw [Combined.projection_eq] at h₁
  have he (j : J) : Combined.read (c j) (q:=q) (r:=r) =
      fun v => Combined.functional q r (c j) (Combined.unpack v (Combined.index (c j))) :=
    funext (Combined.read_eq _)
  simp_rw [he]
  exact h₁


lemma combined_spatial {ν : Measure (Combined.State ι κ q r)} [IsFiniteMeasure ν]
    (hν : Combined.LimitLaw hq hr ht D ν) :
    LimitLaw (r:=r) 0 ht D (ν.map Prod.snd) := by
  intro J _ _ c
  have he : Joint.vector (read (r:=r) ∘ c) ∘ Prod.snd =
      Joint.vector (fun j => Combined.read (q:=q) (r:=r) (.inr (c j))) := by
    funext x
    ext j
    change read (c j) x.2 = Combined.read (.inr (c j)) x
    rcases c j with ⟨_,_⟩|_ <;> rfl
  have hk (j : J) : Combined.kernel ht D (.inr (c j)) = (probe ht D (c j)).data.o.asTest := by
    rcases c j with ⟨_,_⟩|_ <;> rfl
  rw [Measure.map_map (continuous_vector _).measurable measurable_snd,he,combined_gaussian hν]
  simp only [Joint.gram,hk,Flat.Probe.kernel,gaussian,Positive.variance_zero,one_mul,comp_apply]

lemma combined_endpoint {ν : Measure (Combined.State ι κ q r)} [IsFiniteMeasure ν]
    (hν : Combined.LimitLaw hq hr ht D ν) :
    ∀ᵐ x ∂ν, ∀ i, ¬ LocalL2 (x.2.1 i) :=
  ae_of_ae_map measurable_snd.aemeasurable (LimitLaw.not_localL2 (combined_spatial hν)
    ⟨le_rfl,Positive.critical_pos⟩)

def JointLaw (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe)
    (ν : Measure (JointState ι κ q r)) :=
  Combined.LimitLaw hq hr ht D (ν.map (jointHomeomorph hq hr).symm)

variable {ν : Measure (JointState ι κ q r)} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
lemma joint_projection {J : Type*} [Fintype J] (hq : 3/2 < q) (hr : 0 < r)
    (c : J → Combined.Choice ι κ) :
    ν.map (Joint.vector (jointRead ∘ c)) =
      (ν.map (jointHomeomorph hq hr).symm).map (Joint.vector fun j => Combined.read (c j)) := by
  have hc (j) : Measurable (Combined.read (c j) (q:=q) (r:=r)) := by
    rw [←jointRead_eq hq hr]
    exact (continuous_jointRead hq hr _).measurable.comp (jointHomeomorph hq hr).measurable
  rw [Measure.map_map (Joint.vector_meas hc) (jointHomeomorph hq hr).symm.measurable]
  congr 1
  funext x
  ext j
  change jointRead (c j) x = Combined.read (c j) ((jointHomeomorph hq hr).symm x)
  rw [←jointRead_eq hq hr,comp_apply,Homeomorph.apply_symm_apply]

lemma JointLaw.gaussian (hν : JointLaw hq hr ht D ν)
    {J : Type*} [Fintype J] [DecidableEq J] (c : J → Combined.Choice ι κ) :
    ν.map (Joint.vector (jointRead ∘ c)) =
      multivariateGaussian 0 (Joint.gram fun j => Combined.kernel ht D (c j)) :=
  (joint_projection hq hr c).trans (combined_gaussian hν c)

lemma JointLaw.white (hν : JointLaw hq hr ht D ν) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal)
    {J : Type*} [Fintype J] (c : J → Combined.Choice ι κ) :
    ν.map (Joint.vector (jointRead ∘ c)) =
      P'.map (Joint.vector fun j => Transport.white W (Combined.kernel ht D (c j))) :=
  (joint_projection hq hr c).trans (Combined.LimitLaw.white hν W c)

lemma JointLaw.endpoint (hν : JointLaw hq hr ht D ν) :
    ∀ᵐ x ∂ν, ∀ i, ¬ SquareLocal (x.2.1 i).action := by
  have hh := ae_of_ae_map (jointHomeomorph hq hr).symm.measurable.aemeasurable
    (combined_endpoint hν)
  filter_upwards [hh] with x hx
  intro i hi
  apply hx i
  rw [localL2_iff]
  change SquareLocal (distribution (x.2.1 i).windows)
  rw [LocalDistribution.distribution_windows]
  exact hi

end NonlinearEW.StrongSpace
