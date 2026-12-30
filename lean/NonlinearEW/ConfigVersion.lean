import NonlinearEW.ConfigKernel

/-! Raw versions for measurable functions of a mark and a completed sample. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Configuration

variable {S A : Type*} [mS : MeasurableSpace S] [mA : MeasurableSpace A]
   (P : Measure A)

/-- Completion of the sample coordinate retains a raw version outside
a single sample-null set, uniformly in the mark. -/
@[instance_reducible] def sets : MeasurableSpace (S × A) where
  MeasurableSet' B := ∃ C : Set (S × A), MeasurableSet C ∧
     ∀ᵐ ω ∂P, ∀ x, (x,ω) ∈ B ↔ (x,ω) ∈ C
  measurableSet_empty := ⟨∅,MeasurableSet.empty,Eventually.of_forall fun _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro B ⟨C,hc,he⟩
    exact ⟨Cᶜ,hc.compl,he.mono fun _ hh x => not_congr (hh x)⟩
  measurableSet_iUnion := by
    intro B hB
    choose C hC he using hB
    refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω x
    simp only [mem_iUnion,hω]

lemma raw_prod : mS.prod (inferInstance : MeasurableSpace (NullMeasurableSpace A P)) ≤
    sets (S:=S) P := by
  apply sup_le
  · rintro _ ⟨B,hB,rfl⟩
    exact ⟨Prod.fst ⁻¹' B,measurable_fst hB,Eventually.of_forall fun _ _ => Iff.rfl⟩
  · rintro _ ⟨B,hB,rfl⟩
    change Set A at B
    have he : NullMeasurableSet B P := hB
    exact ⟨Prod.snd ⁻¹' toMeasurable P B,measurable_snd (measurableSet_toMeasurable _ _),
      he.toMeasurable_ae_eq.mono fun _ h _ => h.symm⟩

lemma version {F : S × NullMeasurableSpace A P → ℝ≥0∞} (hF : Measurable F) :
    ∃ G : S × A → ℝ≥0∞, Measurable G ∧ ∀ᵐ ω ∂P, ∀ x, F (x,ω) = G (x,ω) := by
  refine Measurable.ennreal_induction (motive := fun f =>
    ∃ G : S × A → ℝ≥0∞, Measurable G ∧ ∀ᵐ ω ∂P, ∀ x, f (x,ω) = G (x,ω)) ?_ ?_ ?_ hF
  · intro c B h
    obtain ⟨C,hC,he⟩ := raw_prod P _ h
    refine ⟨C.indicator (fun _ => c),measurable_const.indicator hC,?_⟩
    filter_upwards [he] with ω hω x
    by_cases hh : (x,ω) ∈ C
    · rw [indicator_of_mem ((hω x).mpr hh),indicator_of_mem hh]
    · rw [indicator_of_notMem (mt (hω x).mp hh),indicator_of_notMem hh]
  · intro f g _ _ _ hf hg
    obtain ⟨U,hU,hu⟩ := hf
    obtain ⟨V,hV,hv⟩ := hg
    refine ⟨U+V,hU.add hV,?_⟩
    filter_upwards [hu,hv] with ω h₁ h₂ x
    simp only [Pi.add_apply,h₁ x,h₂ x]
  · intro f _ _ hf
    choose U hU hu using hf
    refine ⟨fun z => ⨆ n, U n z, Measurable.iSup hU,?_⟩
    filter_upwards [ae_all_iff.mpr hu] with ω hω x
    exact iSup_congr (fun n => hω n x)

def project : NullMeasurableSpace A P → A := id

lemma measurable_project : Measurable (project P) :=
  (@measurable_id A mA).nullMeasurable.measurable' (μ:=P)

lemma project_map : P.completion.map (project P) = P := by
  ext s hs
  rw [Measure.map_apply (measurable_project P) hs]
  rfl

lemma forget_integral {f : NullMeasurableSpace A P → ℝ≥0∞} {g : A → ℝ≥0∞}
    (hg : Measurable g) (he : ∀ᵐ ω ∂P, f ω = g ω) :
    (∫⁻ ω, f ω ∂P.completion) = ∫⁻ ω, g ω ∂P := by
  calc
    _ = ∫⁻ ω, g (project P ω) ∂P.completion := lintegral_congr_ae he
    _ = ∫⁻ x, g x ∂P.completion.map (project P) :=
      (lintegral_map hg (measurable_project P)).symm
    _ = _ := by rw [project_map]

end NonlinearEW.Configuration
