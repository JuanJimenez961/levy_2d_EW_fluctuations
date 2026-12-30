import NonlinearEW.HilbertWhite

/-!
# Realizing a law with prescribed scalar coordinates on another space
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


universe u

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
  {C : Type u} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- A measurable reconstruction of the entire state from real projections.
It depends only on countably many of the supplied coordinates, even if
the whole test family is uncountable. -/
lemma reconstruct [Nonempty E] (f : C → E → ℝ) (hc : ∀ c, Continuous (f c))
    (hs : ∀ x y, (∀ c, f c x = f c y) → x = y) :
    ∃ R : (C → ℝ) → E, Measurable R ∧ ∀ x, R (fun c => f c x) = x := by
  let U (c : C) : Set (E × E) := {p | f c p.1 ≠ f c p.2}
  obtain ⟨A,hA,hU⟩ := TopologicalSpace.isOpen_iUnion_countable U fun c =>
    isOpen_ne_fun ((hc c).comp continuous_fst) ((hc c).comp continuous_snd)
  let := hA.to_subtype
  let Φ (x : E) (c : A) := f c x
  have hΦ : Continuous Φ := continuous_pi fun c => hc c
  have hin : Injective Φ := by
    intro x y hxy
    apply hs x y
    intro c
    by_contra hn
    have hh : (x,y) ∈ ⋃ c, U c := mem_iUnion.mpr ⟨c,hn⟩
    rw [←hU] at hh
    obtain ⟨c,hc',hn'⟩ := mem_iUnion₂.mp hh
    exact hn' (congrFun hxy ⟨c,hc'⟩)
  have hem := hΦ.measurableEmbedding hin
  exact ⟨fun g => hem.invFun fun c => g c,hem.measurable_invFun.comp
    (measurable_pi_iff.mpr fun c => measurable_pi_apply _),hem.leftInverse_invFun⟩

omit [TopologicalSpace E] [PolishSpace E] [BorelSpace E] in
lemma equal_process_laws {ν : Measure E} [IsFiniteMeasure ν] (f : C → E → ℝ)
    (hf : ∀ c, Measurable (f c)) (Y : C → Ω' → ℝ) (hY : ∀ c, Measurable (Y c))
    (he : ∀ {J : Type u} [Fintype J] (c : J → C),
      ν.map (Joint.vector (f ∘ c)) = P'.map (Joint.vector (Y ∘ c))) :
    ν.map (fun x c => f c x) = P'.map (fun ω c => Y c ω) := by
  apply IsProjectiveLimit.unique
    (P := fun s => (ν.map (fun x c => f c x)).map s.restrict) (fun _ => rfl)
  intro s
  have hv := congrArg (Measure.map (WithLp.ofLp (p := 2))) (he (Subtype.val : s → C)).symm
  rw [Measure.map_map (WithLp.measurable_ofLp _ _) (Joint.vector_meas (Y:=Y ∘ (Subtype.val : s → C)) fun j => hY _),
    Measure.map_map (WithLp.measurable_ofLp _ _) (Joint.vector_meas (Y:=f ∘ (Subtype.val : s → C)) fun j => hf _)] at hv
  have hs : Measurable (s.restrict : (C → ℝ) → (s → ℝ)) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply _
  dsimp only
  rw [Measure.map_map hs (measurable_pi_iff.mpr hY),
    Measure.map_map hs (measurable_pi_iff.mpr hf)]
  exact hv

/-- A modification on the *given* probability space of the coordinate
process. Equality for each coordinate is almost sure, without a common
null set over an uncountable test space. -/
theorem realize {ν : Measure E} [IsProbabilityMeasure ν] (f : C → E → ℝ)
    (hc : ∀ c, Continuous (f c)) (hs : ∀ x y, (∀ c, f c x = f c y) → x = y)
    (Y : C → Ω' → ℝ) (hY : ∀ c, Measurable (Y c))
    (he : ∀ {J : Type u} [Fintype J] (c : J → C),
      ν.map (Joint.vector (f ∘ c)) = P'.map (Joint.vector (Y ∘ c))) :
    ∃ Z : Ω' → E, Measurable Z ∧ P'.map Z = ν ∧ ∀ c, f c ∘ Z =ᵐ[P'] Y c := by
  let : Nonempty E := (nonempty_of_measure_ne_zero (μ:=ν) (s:=univ) (by simp)).to_type
  obtain ⟨R,hR,hf⟩ := reconstruct f hc hs
  have hm : Measurable (fun x c => f c x) := measurable_pi_iff.mpr fun c => (hc c).measurable
  have hn : Measurable (fun ω c => Y c ω) := measurable_pi_iff.mpr hY
  have hh := equal_process_laws f (fun c => (hc c).measurable) Y hY he
  refine ⟨R ∘ fun ω c => Y c ω, hR.comp hn,?_,fun c => ?_⟩
  · rw [←Measure.map_map hR hn,←hh,Measure.map_map hR hm,
      show R ∘ (fun x c => f c x) = id from funext hf,Measure.map_id]
  · have hi : ∀ᵐ z ∂P'.map (fun ω c => Y c ω), f c (R z) = z c := by
      rw [←hh,ae_map_iff (p:=fun z => f c (R z) = z c) hm.aemeasurable
        (measurableSet_eq_fun ((hc c).measurable.comp hR) (measurable_pi_apply c))]
      filter_upwards with x
      rw [hf]
    exact ae_of_ae_map hn.aemeasurable hi

omit [PolishSpace E] in
lemma weak_of_law {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [IsProbabilityMeasure P'] {ν : Measure E} [IsProbabilityMeasure ν]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop id P ν) (hZ : Measurable Z) (hν : P'.map Z = ν) :
    TendstoInDistribution X atTop Z P P' := by
  refine ⟨h.forall_aemeasurable,hZ.aemeasurable,?_⟩
  simpa only [Measure.map_id,hν] using! h.tendsto

end NonlinearEW.StrongSpace
