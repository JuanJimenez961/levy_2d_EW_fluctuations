import NonlinearEW.CorrectionEnergySecond

/-!
# Both estimates of (Rvar) for a flat initial condition

The stochastic kernel is ordered. The deterministic integral with
the additional mark weight uses its symmetric extension and thus
has twice the value of the ordered integral.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable (D : Flat.Probe) {M : ℝ}

def symmetricKept (α β M : ℝ) (z y : Z) :=
  kept D α β 0 (ceiling α M) (gap α) z y + kept D α β 0 (ceiling α M) (gap α) y z

def symmetricWeightedMass (α β M : ℝ) :=
  ∫ z, ∫ y, (mark α 0 (ceiling α M) z.2.2 + mark α 0 (ceiling α M) y.2.2) *
    (symmetricKept D α β M z y)^2 ∂intensity 2 α ∂intensity 2 α

lemma symmetricKept_sq (α β M : ℝ) (z y : Z) :
    symmetricKept D α β M z y ^ 2 =
      kept D α β 0 (ceiling α M) (gap α) z y ^ 2 +
      kept D α β 0 (ceiling α M) (gap α) y z ^ 2 := by
  have he (u v : Z) (h : u.1 ≤ v.1) :
      kept D α β 0 (ceiling α M) (gap α) u v = 0 := by
    simp [kept,K_before D α β 0 (ceiling α M) u v h]
  rcases le_total z.1 y.1 with h|h
  · simp [symmetricKept,he z y h]
  · simp [symmetricKept,he y z h]

theorem symmetricWeightedMass_eq {α β : ℝ} (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (hM : 1 ≤ M) : symmetricWeightedMass D α β M = 2 * weightedMass D α β M := by
  let μ := intensity 2 α
  let F := fun p : Z × Z =>
    (mark α 0 (ceiling α M) p.1.2.2 + mark α 0 (ceiling α M) p.2.2.2) *
      (kept D α β 0 (ceiling α M) (gap α) p.1 p.2)^2
  have hi : Integrable F (μ.prod μ) := weightedMass_integrable D hα h₂ hβ hM
  have hv : Integrable (fun p => F p + F p.swap) (μ.prod μ) := hi.add hi.swap
  have he : (∫ p, F p ∂μ.prod μ) = weightedMass D α β M := integral_prod F hi
  calc
    _ = ∫ z, ∫ y, (F (z,y) + F (y,z)) ∂μ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae
        (ae_of_all _ fun y => ?_))
      simp only [F,symmetricKept_sq]
      ring
    _ = ∫ p, (F p + F p.swap) ∂μ.prod μ := (integral_prod _ hv).symm
    _ = _ := by
      have hi' : Integrable (fun p => F p.swap) (μ.prod μ) := hi.swap
      rw [integral_add hi hi',integral_prod_swap F,he,two_mul]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include hN ha hb hβ h hg hM

/-- The stochastic variance asymptotic and the extra-mark bound in (Rvar). -/
theorem retained_variance :
    Tendsto (fun n => ((∫ ω, second D (P n) (N n) (α n) (β n)
        (ceiling (α n) M) (gap (α n)) ω ^ 2 ∂P n) -
      (D.data.o.asTest.variance:ℝ) / (2*Real.pi) * g (α n) (strength (α n) (β n))) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) ∧
    (fun n => symmetricWeightedMass D (α n) (β n) M) =O[atTop]
      (fun n => (2-α n) * g (α n) (strength (α n) (β n))) := by
  constructor
  · refine (keptMass_limit D ha hb hβ h hg hM).congr' (Eventually.of_forall fun n => ?_)
    simp only [second_moment D (ha n) (hb n) (hβ n) hM (hN n)]
  · exact ((weightedMass_isBigO D ha hb hβ h hg hM).const_mul_left 2).congr
      (fun n => (symmetricWeightedMass_eq D (ha n) (hb n) (hβ n) hM).symm) (fun _ => rfl)

end NonlinearEW.Sharp.Expansion
