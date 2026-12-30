import NonlinearEW.SobolevBand

/-!
# Density of real Schwartz evaluations in the full Sobolev dual
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Sobolev
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {s : ℝ}

def representative (s : ℝ) : 𝓢(E,ℂ) →ₗ[ℝ] H^{s}(E) where
  toFun ψ := (InnerProductSpace.toDual ℝ H^{s}(E)).symm (realTest s ψ)
  map_add' ψ χ := by
    rw [←map_add]
    congr 1
    ext x
    simp only [realTest_apply,map_add,Complex.add_re,add_apply]
  map_smul' a ψ := by
    apply (InnerProductSpace.toDual ℝ H^{s}(E)).injective
    simp only [LinearIsometryEquiv.apply_symm_apply,map_smulₛₗ,starRingEnd_apply,star_trivial]
    ext x
    simp only [smul_apply,realTest_apply,RingHom.id_apply]
    rw [← IsScalarTower.algebraMap_smul ℂ a ψ,map_smul,IsScalarTower.algebraMap_smul,
      Complex.smul_re]

lemma representative_eval (s : ℝ) (ψ : 𝓢(E,ℂ)) (x : H^{s}(E)) :
    ⟪representative s ψ,x⟫ = realTest s ψ x :=
  InnerProductSpace.toDual_symm_apply

lemma representative_dense (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s : ℝ) :
    (LinearMap.range (representative (E:=E) s)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  apply eq_of_realTest
  intro ψ
  rw [map_zero,← representative_eval]
  exact (Submodule.mem_orthogonal _ _).mp hv _ (LinearMap.mem_range_self _ ψ)

theorem dense_tests (A : H^{s}(E) →L[ℝ] ℝ) :
    ∃ ψ : ℕ → 𝓢(E,ℂ), Tendsto (fun i => realTest s (ψ i)) atTop (𝓝 A) := by
  let T := InnerProductSpace.toDual ℝ H^{s}(E)
  have h : T.symm A ∈ (LinearMap.range (representative (E:=E) s)).topologicalClosure :=
    by rw [representative_dense]; exact Submodule.mem_top
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show T.symm A ∈ closure (Set.range (representative (E:=E) s)) from h)
  choose ψ hψ using hx
  refine ⟨ψ,?_⟩
  have hi := (T.continuous.tendsto _).comp ht
  rw [T.apply_symm_apply] at hi
  refine hi.congr fun i => ?_
  rw [Function.comp_apply,←hψ i]
  exact T.apply_symm_apply _


end NonlinearEW.StrongSpace
