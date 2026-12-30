import NonlinearEW.SobolevLocal

/-!
# Passing a countable Hilbert limit to the local Sobolev space

The closed distribution identities are checked first for deterministic
integrands, then for versions of the stochastic integrals, and finally on
the limiting law. The conclusion is convergence in the subspace topology.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {s : ℝ} {d : ℕ}

lemma input_ext {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    {F G : Input d H} (h : ∀ z, F.val z = G.val z) : F = G := by
  cases F
  cases G
  congr 1
  exact funext h

section One

variable {α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} {X : ℕ → Ω → H^{s}(E)}

theorem compatible_ae (F : ℕ → Input d H^{s}(E))
    (hc : ∀ z, (fun j => (F j).val z) ∈ localSet E s)
    (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α)
    (hX : ∀ j, Hilbert.IsIntegral (F j) α N P (X j)) :
    ∀ᵐ ω ∂P, (fun j => X j ω) ∈ localSet E s := by
  have hm : Measurable (fun ω j => X j ω) := Measurable.of_eval (fun j => (hX j).meas)
  simp only [localSet_iff]
  apply ae_all_iff.mpr
  intro j
  let Q := fun (ψ : 𝓢(E,ℂ)) (v : ℕ → H^{s}(E)) =>
    test s ψ (v j) = test s ((window E j).times ψ) (v (j+1))
  refine ae_all_closed (Q := Q) hm (fun ψ => isClosed_eq
    ((test s ψ).continuous.comp (continuous_apply j))
    ((test s ((window E j).times ψ)).continuous.comp (continuous_apply (j+1)))) ?_
  intro ψ
  have he : (F j).map (test s ψ) =
      (F (j+1)).map (test s ((window E j).times ψ)) :=
    input_ext fun z => (localSet_iff _).mp (hc z) j ψ
  have hx := (hX j).map (test s ψ) hN ha
  rw [he] at hx
  exact hx.ae_unique ((hX (j+1)).map (test s ((window E j).times ψ)) hN ha) hN ha

end One

variable {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]

/-- The norm topology at each cut-off and all cross-covariances survive the
passage to the closed local space. -/
theorem exists_local_limit (F : ℕ → Input d H^{s}(E))
    (hc : ∀ z, (fun j => (F j).val z) ∈ localSet E s)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2)) :
    ∃ (Y : (n : ℕ) → Ω n → Local E s) (ρ : ProbabilityMeasure (Local E s)),
      (∀ j n, Hilbert.IsIntegral (F j) (α n) (N n) (P n) (fun ω => (Y n ω).val j)) ∧
      FamilyLaw F ((ρ : Measure (Local E s)).map Subtype.val) ∧
      TendstoInDistribution Y atTop id P (ρ : Measure (Local E s)) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := exists_countable_limit F hN ha h₂ ht
  have hm (n) : Measurable (fun ω j => X j n ω) := Measurable.of_eval fun j => (hX j n).meas
  obtain ⟨Y,ρ,hY,he,eρ,hρ⟩ := closed_limit (localSet_closed s) (localSet_nonempty s) hm hlim
    (fun n => compatible_ae F hc (hN n) (ha n) (fun j => hX j n))
  refine ⟨Y,ρ,?_,by rwa [eρ],hρ⟩
  intro j n
  refine (hX j n).congr
    ((measurable_pi_apply j).comp (measurable_subtype_coe.comp (hY n))) ?_
  exact (he n).symm.mono fun _ h => congrFun h j

end NonlinearEW.Sobolev
