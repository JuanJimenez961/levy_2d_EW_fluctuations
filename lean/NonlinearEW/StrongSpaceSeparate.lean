import NonlinearEW.SobolevJoint

/-!
# Uniqueness of a probability law from finite families of separating observations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace



universe u

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [PolishSpace E] {C : Type u} {μ ν : Measure E}
  [IsFiniteMeasure μ]

/-- In a Polish state space a continuous separating family contains a
countable separating subfamily. Hence its finite-dimensional distributions
determine the full Borel probability law. -/
lemma measure_ext (f : C → E → ℝ) (hc : ∀ c, Continuous (f c))
    (hs : ∀ x y, (∀ c, f c x = f c y) → x = y)
    (he : ∀ {J : Type u} [Fintype J] (c : J → C),
      μ.map (Joint.vector (f ∘ c)) = ν.map (Joint.vector (f ∘ c))) : μ = ν := by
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
  apply (hΦ.measurableEmbedding hin).map_injective
  apply IsProjectiveLimit.unique (P := fun s => (μ.map Φ).map s.restrict) (fun _ => rfl)
  intro s
  have hv := congrArg (Measure.map (WithLp.ofLp (p := 2)))
    (he (fun j : s => (j.val : C))).symm
  have hm : Measurable (Joint.vector (f ∘ fun j : s => (j.val : C))) :=
    Joint.vector_meas fun j => (hc _).measurable
  rw [Measure.map_map (WithLp.measurable_ofLp _ _) hm,
    Measure.map_map (WithLp.measurable_ofLp _ _) hm] at hv
  dsimp only
  rw [Measure.map_map s.continuous_restrict.measurable hΦ.measurable,
    Measure.map_map s.continuous_restrict.measurable hΦ.measurable]
  exact hv

end NonlinearEW.StrongSpace
