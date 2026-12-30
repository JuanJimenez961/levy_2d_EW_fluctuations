import NonlinearEW.SobolevLocalization

/-!
# Equivalence with distributions carrying all compact-cutoff seminorms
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
variable {s : ℝ}

/-- Distributions on compact tests all of whose smooth compact
localizations belong to the specified global Bessel potential space.
There is no growth assumption at infinity. -/
structure LocalDistribution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s : ℝ) where
  action : DistributionOn E
  regular : ∀ φ : Cutoff E, ∃ u : H^{s}(E), ∀ ψ : 𝓢(E,ℂ),
    test s ψ u = action (productTest φ ψ)

namespace LocalDistribution

def sectionAt (u : LocalDistribution E s) (φ : Cutoff E) := (u.regular φ).choose

lemma evaluate (u : LocalDistribution E s) (φ : Cutoff E) (ψ : 𝓢(E,ℂ)) :
    test s ψ (u.sectionAt φ) = u.action (productTest φ ψ) := (u.regular φ).choose_spec ψ

lemma ext_action {u v : LocalDistribution E s} (h : u.action = v.action) : u = v := by
  cases u
  cases v
  congr

/-- The initial topology of *all* localization operators, without
choosing any particular exhaustion. -/
instance : TopologicalSpace (LocalDistribution E s) :=
  TopologicalSpace.induced sectionAt inferInstance

lemma continuous_sectionAt (φ : Cutoff E) :
    Continuous (fun u : LocalDistribution E s => u.sectionAt φ) :=
  (continuous_apply φ).comp (continuous_induced_dom (f:=sectionAt))

def windows (u : LocalDistribution E s) : Local E s :=
  ⟨fun j => u.sectionAt (window E j), (localSet_iff _).mpr (by
    intro j ψ
    rw [evaluate,evaluate]
    congr 1
    apply TestFunction.ext
    intro x
    rw [productTest_apply,productTest_apply,Cutoff.times_apply,←mul_smul,mul_comm,
      window_absorb])⟩

lemma continuous_windows : Continuous (windows (E:=E) (s:=s)) :=
  (continuous_pi (fun j => continuous_sectionAt (window E j))).subtype_mk _

lemma distribution_windows (u : LocalDistribution E s) :
    distribution u.windows = u.action := by
  ext ψ
  have he : productTest (window E (compact ψ).level) (compact ψ).val = ψ := by
    apply TestFunction.ext
    intro x
    change ((window E (compact ψ).level).times (compact ψ).val) x = _
    rw [(compact ψ).times_eq le_rfl]
    rfl
  change test s (compact ψ).val (u.sectionAt (window E (compact ψ).level)) = _
  rw [evaluate,he]

def fromWindows (hr : 0 ≤ r) (v : Local E (-r)) : LocalDistribution E (-r) where
  action := distribution v
  regular φ := ⟨localize hr φ v,localize_test hr φ v⟩

lemma sectionAt_fromWindows (hr : 0 ≤ r) (v : Local E (-r)) (φ : Cutoff E) :
    (fromWindows hr v).sectionAt φ = localize hr φ v := by
  apply BesselPotentialSpace.ext
  ext ψ
  rw [←test_apply,←test_apply,evaluate,localize_test]
  rfl

lemma continuous_fromWindows (hr : 0 ≤ r) : Continuous (fromWindows (E:=E) hr) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro φ
  simp only [Function.comp_apply,sectionAt_fromWindows]
  exact continuous_localize hr φ

/-- The countable compatible-window model and the all-cutoff definition
are homeomorphic. In particular each determines exactly the same weak
convergence statement. -/
def homeomorph (hr : 0 ≤ r) : Local E (-r) ≃ₜ LocalDistribution E (-r) where
  toFun := fromWindows hr
  invFun := windows
  left_inv v := distribution_injective _ (distribution_windows (fromWindows hr v))
  right_inv u := ext_action (distribution_windows u)
  continuous_toFun := continuous_fromWindows hr
  continuous_invFun := continuous_windows

end LocalDistribution

end Multiplier
end NonlinearEW.Sobolev
