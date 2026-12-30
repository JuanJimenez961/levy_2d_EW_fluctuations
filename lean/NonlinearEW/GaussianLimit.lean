import NonlinearEW.SignedIntegral

/-!
# Gaussian limit for signed deterministic integrals

Every row is allowed its own probability space and its own Poisson noise.
Only the noise law and the deterministic test are inputs. The proof includes
construction by lower mark cutoffs and identification of the limit law.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace NonlinearEW
variable {d : ℕ} {α : ℕ → ℝ}

theorem tendsto_signedCF (B : Test d) (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
    (h : Tendsto α atTop (𝓝 2)) (u : ℝ) :
    Tendsto (fun n => signedCF B (α n) u) atTop
      (𝓝 (charFun (gaussianReal 0 B.variance) u)) := by
  have h₁ := (B.tendsto_mass ha hb h).ofReal.mul (tendsto_symbol ha hb h u)
  have h₂ := (B.opposite.tendsto_mass ha hb h).ofReal.mul (tendsto_symbol ha hb h (-u))
  have hs := Complex.continuous_exp.continuousAt.tendsto.comp (h₁.add h₂)
  rw [charFun_gaussianReal]
  have hmass := congrArg Complex.ofReal B.mass_add_opposite
  rw [Complex.ofReal_add] at hmass
  convert hs using 2
  congr 1
  rw [← hmass]
  push_cast
  ring_nf

theorem IsIntegral.ae_unique {Ω : Type*} [MeasurableSpace Ω]
    {N : Kernel Ω (Atom (Fin d → ℝ))} {P : Measure Ω}
    {B : Test d} {a : ℝ} {X Y : Ω → ℝ} (hX : IsIntegral B a N P X)
    (hY : IsIntegral B a N P Y) : X =ᵐ[P] Y :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    one_ne_zero ENNReal.one_ne_top hX.approx)
    (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top hY.approx)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom (Fin d → ℝ))} [∀ n, IsSFiniteKernel (N n)]

/-- Distributional convergence for every choice of versions of the integrals. -/
theorem gaussian_limit (B : Test d)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, IsIntegral B (α n) (N n) (P n) (X n)) :
    TendstoInDistribution X atTop id P (gaussianReal 0 B.variance) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hX n).meas.aemeasurable)
    measurable_id.aemeasurable
  intro u
  rw [Measure.map_id]
  apply (tendsto_signedCF B ha hb h u).congr'
  refine Eventually.of_forall (fun n => ?_)
  obtain ⟨Y,hY,law⟩ := exists_integral B (hN n) (ha n) (hb n)
  dsimp only
  rw [Measure.map_congr ((hX n).ae_unique hY), law]

/-- Existence and convergence from the Mecke equations, including variance zero. -/
theorem exists_integrals_gaussian_limit (B : Test d)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity d (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    ∃ X : (n : ℕ) → Ω n → ℝ,
      (∀ n, IsIntegral B (α n) (N n) (P n) (X n)) ∧
      TendstoInDistribution X atTop id P (gaussianReal 0 B.variance) := by
  choose X hX _ using (fun n => exists_integral B (hN n) (ha n) (hb n))
  exact ⟨X, hX, gaussian_limit B hN ha hb h hX⟩

end NonlinearEW
