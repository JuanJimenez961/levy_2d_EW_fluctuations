import NonlinearEW.HilbertSlutsky

/-!
# Joint Hilbert CLT under convergence of coordinatewise errors

Each comparison uses the Poisson noise of its own row. This allows joint
families containing both exactly linear and nonlinear components, even
when the respective errors are estimated in different ways.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {α : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]

variable {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

def Compared {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (F : Input d H) (α : ℕ → ℝ) (N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ)))
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → H) : Prop :=
  ∀ Y : (n : ℕ) → Ω n → H, (∀ n, IsIntegral F (α n) (N n) (P n) (Y n)) →
    Tendsto (fun n => eLpNorm (X n - Y n) 1 (P n)) atTop (𝓝 0)

omit [∀ n, IsSFiniteKernel (N n)] in
lemma compared_refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {F : Input d H} {X : (n : ℕ) → Ω n → H}
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n)
    (hX : ∀ n, IsIntegral F (α n) (N n) (P n) (X n)) : Compared F α N P X := by
  intro Y hY
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [eLpNorm_congr_ae (((hX n).ae_unique (hY n) (hN n) (ha n)).sub
    (EventuallyEq.refl _ (Y n))),sub_self,eLpNorm_zero]

theorem compared_limit (F : ∀ i, Input d (E i))
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    {X : ∀ i, (n : ℕ) → Ω n → E i} (hm : ∀ i n, Measurable (X i n))
    (he : ∀ i, Compared (F i) α N P (X i)) :
    ∃ ν : ProbabilityMeasure (∀ i, E i), FamilyLaw F ν ∧
      TendstoInDistribution (fun n ω i => X i n ω) atTop id P (ν : Measure (∀ i, E i)) := by
  obtain ⟨Y,ν,hY,hν,ht'⟩ := exists_countable_limit F hN ha h₂ ht
  refine ⟨ν,hν,slutsky ht' (fun n => Measurable.of_eval (fun i => hm i n)) ?_⟩
  refine vanishes_pi fun i => vanishes_of_mean ?_ (he i (Y i) (hY i))
  exact fun n => (hm i n).sub (hY i n).meas

theorem closed_compared_limit (F : ∀ i, Input d (E i))
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
    {S : Set (∀ i, E i)} (hS : IsClosed S) (hs : S.Nonempty)
    {X : ∀ i, (n : ℕ) → Ω n → E i} (hm : ∀ i n, Measurable (X i n))
    (he : ∀ i, Compared (F i) α N P (X i))
    (hc : ∀ n, ∀ᵐ ω ∂P n, (fun i => X i n ω) ∈ S) :
    ∃ (Y : (n : ℕ) → Ω n → S) (ρ : ProbabilityMeasure S),
      (∀ n, Measurable (Y n)) ∧ (∀ n, (fun ω => (Y n ω : ∀ i, E i)) =ᵐ[P n]
        (fun ω i => X i n ω)) ∧ FamilyLaw F ((ρ : Measure S).map Subtype.val) ∧
      TendstoInDistribution Y atTop id P (ρ : Measure S) := by
  obtain ⟨ν,hν,ht'⟩ := compared_limit F hN ha h₂ ht hm he
  obtain ⟨Y,ρ,hY,hX,hρ,hlim⟩ := closed_limit hS hs
    (fun n => Measurable.of_eval (fun i => hm i n)) ht' hc
  exact ⟨Y,ρ,hY,hX,by rwa [hρ],hlim⟩

end NonlinearEW.Hilbert
