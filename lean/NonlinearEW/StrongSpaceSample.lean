import NonlinearEW.StrongSpaceState

/-!
# The actual predictable mild field and additional bounded integrable Borel probes
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β t : ℝ}

lemma local_version (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : α < 2) (hβ : 0 < β) (hr : 0 < r) (ht : 0 < t) :
    ∃ X : Ω → Local Space2 (-r), LocalVersion P (mild N α β ht) X := by
  classical
  choose Y hY using fun j => mild_version hN ha hb hβ.le hr ht (window Space2 j)
  let Z (ω : Ω) (j : ℕ) := Y j ω
  have hm : Measurable Z := Measurable.of_eval fun j => (hY j).meas
  obtain ⟨v,hv⟩ := localSet_nonempty (E:=Space2) (-r)
  let f : (ℕ → H^{-r}(Space2)) → Local Space2 (-r) := fun x =>
    if h : x ∈ localSet Space2 (-r) then ⟨x,h⟩ else ⟨v,hv⟩
  have hf : Measurable f := Measurable.dite (f:=id) (g:=fun _ => ⟨v,hv⟩)
    measurable_id measurable_const (localSet_closed _).measurableSet
  refine ⟨f ∘ Z,hf.comp hm,fun j => (hY j).congr
    ((measurable_pi_apply j).comp (measurable_subtype_coe.comp (hf.comp hm))) ?_⟩
  filter_upwards [version_compatible hY] with ω hω
  change Z ω ∈ localSet _ _ at hω
  simp only [Function.comp_apply,f,dite_eq_left hω,Z]

structure Sample (N : Kernel Ω Profile.Z) (P : Measure Ω) (α β : ℝ)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) (X : Ω → State ι κ r) : Prop where
  meas : Measurable X
  field : ∀ i, LocalVersion P (mild N α β (ht i)) (fun ω => (X ω).1 i)
  tests : ∀ k, (fun ω => (X ω).2 k) =ᵐ[P] Flat.mildObservation (D k) N α β

lemma sample_exists (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : α < 2) (hβ : 0 < β) (hr : 0 < r)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ X : Ω → State ι κ r, Sample N P α β ht D X := by
  choose Y hY using fun i => local_version hN ha hb hβ hr (ht i)
  let X (ω : Ω) := (fun i => Y i ω,fun k => (D k).data.normalized N α β ω)
  refine ⟨X,(Measurable.of_eval fun i => (hY i).meas).prodMk
    (Measurable.of_eval fun k => (D k).data.normalized_meas),hY,fun k => ?_⟩
  change (D k).data.normalized _ _ _ =ᵐ[_] _
  rw [(D k).normalization]
  exact Flat.tested_mild_eq _ hN ha hβ.le

variable {ht : ∀ i, 0 < T i} {X : Ω → State ι κ r}

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Sample.observation (hX : Sample N P α β ht D X) (c : Choice ι κ) :
    read c ∘ X =ᵐ[P] Flat.mildObservation (probe ht D c) N α β := by
  rcases c with ⟨i,ψ⟩|k
  · exact (hX.field i).observation ψ
  · exact hX.tests k

lemma Sample.eventuallyEq (hX : Sample N P α β ht D X)
    (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α) (hβ : 0 < β)
    {J : Type*} [Fintype J] (c : J → Choice ι κ) :
    Joint.vector (read ∘ c) ∘ X =ᵐ[P] Joint.vector
      (fun j => (probe ht D (c j)).fluctuation N α β) := by
  filter_upwards [ae_all_iff.mpr (fun j => (hX.observation (c j)).trans
    (Flat.tested_mild_eq _ hN ha hβ.le).symm)] with ω hω
  ext j
  exact hω j

end NonlinearEW.StrongSpace
