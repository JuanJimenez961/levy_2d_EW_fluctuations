import NonlinearEW.StrongSpaceSeparate

/-!
# The joint spatial state and its separating family of tested values
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}

def localized (j : ℕ) (ψ : 𝓢(Space2,ℂ)) : CompactTest Space2 where
  val := (window Space2 j).times ψ
  compact := by
    have he : ⇑((window Space2 j).times ψ) = (window Space2 j).val • (⇑ψ) :=
      funext fun x => Cutoff.times_apply _ _ _
    rw [he]
    exact (window Space2 j).compact.smul_right

lemma realPair_localized (j : ℕ) (ψ : 𝓢(Space2,ℂ)) (v : Local Space2 r) :
    (localized j ψ).realPair r v = realTest r ψ (v.val j) := by
  have he (n : ℕ) (hn : j+1 ≤ n) :
      test r ψ (v.val j) = test r ((window Space2 j).times ψ) (v.val n) := by
    induction n, hn using Nat.le_induction with
    | base => exact (localSet_iff _).mp v.property _ _
    | succ n hn ih =>
      rw [ih,(localSet_iff _).mp v.property n]
      congr 2
      ext x
      simp only [Cutoff.times_apply]
      by_cases hx : (window Space2 j).val x = 0
      · rw [hx,zero_smul,smul_zero]
      have hw : (window Space2 n).val x = 1 := by
        apply window_one
        have h₁ := lt_of_not_ge (mt (window_zero j (x:=x)) hx)
        have h₂ : (j:ℝ)+1 ≤ n := by exact_mod_cast hn
        linarith
      rw [hw,one_smul]
  rw [(localized j ψ).realPair_eq (le_max_left _ (j+1))]
  exact congrArg Complex.re (he _ (le_max_right _ _)).symm

abbrev State (ι κ : Type*) (r : ℝ) := (ι → Local Space2 (-r)) × (κ → ℝ)
abbrev Choice (ι κ : Type*) := (ι × CompactTest Space2) ⊕ κ

def read : Choice ι κ → State ι κ r → ℝ
  | .inl (i,ψ), x => ψ.realPair (-r) (x.1 i)
  | .inr k, x => x.2 k

def probe (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) : Choice ι κ → Flat.Probe
  | .inl (i,ψ) => ψ.probe (ht i)
  | .inr k => D k

lemma continuous_read (c : Choice ι κ) : Continuous (read (r:=r) c) := by
  rcases c with ⟨i,ψ⟩|k
  · exact (ψ.continuous_realPair _).comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_apply k).comp continuous_snd

lemma read_ext (x y : State ι κ r) (he : ∀ c, read c x = read c y) : x = y := by
  refine Prod.ext (funext fun i => Subtype.ext (funext fun j => eq_of_realTest fun ψ => ?_))
    (funext fun k => he (.inr k))
  rw [←realPair_localized,←realPair_localized]
  exact he (.inl (i,localized j ψ))

lemma read_measure_ext [Countable ι] [Countable κ] {μ ν : Measure (State ι κ r)}
    [IsFiniteMeasure μ] (he : ∀ {J : Type (max u w)} [Fintype J] (c : J → Choice ι κ),
      μ.map (Joint.vector (read ∘ c)) = ν.map (Joint.vector (read ∘ c))) : μ = ν := by
  let : PolishSpace (Local Space2 (-r)) := (localSet_closed _).polishSpace
  exact measure_ext read continuous_read read_ext he

end NonlinearEW.StrongSpace
