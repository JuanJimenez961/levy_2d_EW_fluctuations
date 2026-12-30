import NonlinearEW.SobolevMultiplier
import NonlinearEW.SobolevWhite
import Mathlib.Analysis.Distribution.Distribution

/-!
# From compact test functions to Schwartz functions
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

open scoped Distributions
open TopologicalSpace
abbrev SmoothTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : Opens E), ℂ)

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def compact (ψ : SmoothTests E) : CompactTest E where
  val := (TestFunctionClass.map_hasCompactSupport ψ).toSchwartzMap
    (TestFunctionClass.map_contDiff ψ)
  compact := TestFunctionClass.map_hasCompactSupport ψ

def smoothTest (ψ : CompactTest E) : SmoothTests E :=
  ⟨ψ.val,ψ.val.smooth ⊤,ψ.compact,subset_univ _⟩

@[simp] lemma compact_smoothTest (ψ : CompactTest E) : compact (smoothTest ψ) = ψ := by
  cases ψ
  rfl

@[simp] lemma smoothTest_compact (ψ : SmoothTests E) : smoothTest (compact ψ) = ψ := rfl

def restrictSchwartz (K : Compacts E) : 𝓓_{K}(E,ℂ) →ₗ[ℂ] 𝓢(E,ℂ) where
  toFun f := f.hasCompactSupport.toSchwartzMap f.contDiff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma continuous_restrictSchwartz (K : Compacts E) : Continuous (restrictSchwartz K) := by
  obtain ⟨R,hR⟩ := K.isCompact.isBounded.exists_norm_le
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
    (schwartz_withSeminorms ℂ E ℂ) (restrictSchwartz K) fun n => ?_
  refine ⟨{n.2},⟨|R|^n.1,by positivity⟩,fun f => ?_⟩
  rw [Finset.sup_singleton]
  refine (restrictSchwartz K f).seminorm_le_bound ℂ n.1 n.2
    (show 0 ≤ |R|^n.1 * ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K n.2 f from
      mul_nonneg (by positivity) (apply_nonneg _ _)) ?_
  intro x
  change ‖x‖^n.1 * ‖iteratedFDeriv ℝ n.2 f x‖ ≤
    |R|^n.1 * ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K n.2 f
  by_cases hx : x ∈ K
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hR x hx).trans (le_abs_self _)) _)
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ)
      (norm_nonneg _) (by positivity)
  rw [f.iteratedFDeriv_zero_on_compl hx,Pi.zero_apply,norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

end

end Multiplier
end NonlinearEW.Sobolev
