import NonlinearEW.SobolevCompactTests

/-!
# The distribution defined by a compatible sequence of Sobolev windows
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

/-- A distribution on complex-valued compact smooth test functions. -/
abbrev DistributionOn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  SmoothTests E →L[ℂ] ℂ

lemma pairing_at (ψ : CompactTest E) (v : Local E s) {n : ℕ}
    (hn : ∀ m ≥ n, ∀ x ∈ tsupport ψ.val, (window E m).val x = 1) :
    ψ.pairing s v = test s ψ.val (v.val n) := by
  have he (m) (hm : n ≤ m) : test s ψ.val (v.val m) = test s ψ.val (v.val n) := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hh : (window E m).times ψ.val = ψ.val := by
        ext x
        rw [Cutoff.times_apply]
        by_cases hx : ψ.val x = 0
        · rw [hx,smul_zero]
        rw [hn m hm x (subset_tsupport _ hx),one_smul]
      rw [←ih,(localSet_iff _).mp v.property m ψ.val,hh]
  rw [ψ.pairing_eq (le_max_left _ n)]
  exact he _ (le_max_right _ _)

def distribution (v : Local E s) : DistributionOn E :=
  TestFunction.mkCLM ℂ (fun f => (compact f).pairing s v)
    (fun f g => by
      let n := max (compact (f+g)).level (max (compact f).level (compact g).level)
      rw [(compact (f+g)).pairing_eq (j:=n) (le_max_left _ _),
        (compact f).pairing_eq (j:=n) (le_trans (le_max_left _ _) (le_max_right _ _)),
        (compact g).pairing_eq (j:=n) (le_trans (le_max_right _ _) (le_max_right _ _))]
      exact map_add (v.val n).toDistr (compact f).val (compact g).val)
    (fun c f => by
      let n := max (compact (c • f)).level (compact f).level
      rw [(compact (c • f)).pairing_eq (j:=n) (le_max_left _ _),
        (compact f).pairing_eq (j:=n) (le_max_right _ _)]
      exact map_smul (v.val n).toDistr c (compact f).val)
    (fun K hK => by
      obtain ⟨n,hn⟩ := eventually_atTop.mp (window_exhausts K.isCompact)
      have he : (fun f => (compact f).pairing s v) ∘
          (TestFunction.ofSupportedIn hK : 𝓓_{K}(E,ℂ) → SmoothTests E) =
          (v.val n).toDistr ∘ restrictSchwartz K := by
        funext f
        exact pairing_at _ v fun m hm x hx => hn m hm x (f.tsupport_subset hx)
      rw [he]
      exact (v.val n).toDistr.continuous.comp (continuous_restrictSchwartz K))

lemma distribution_compact (v : Local E s) (ψ : CompactTest E) :
    distribution v (smoothTest ψ) = ψ.pairing s v := by
  change (compact (smoothTest ψ)).pairing s v = _
  rw [compact_smoothTest]

/-- The same distribution in Mathlib's real-test convention. -/
def realDistribution (v : Local E s) : 𝓓'((⊤ : Opens E),ℂ) :=
  ((distribution v).restrictScalars ℝ).comp (TestFunction.postcompCLM Complex.ofRealCLM)

end Multiplier
end NonlinearEW.Sobolev
