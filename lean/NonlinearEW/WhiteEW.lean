import NonlinearEW.GaussianWhite
import NonlinearEW.MildBridge

/-! The weak-coupling limit with the stochastic integral on the right-hand side. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open White Flat
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
  {ξ : LevyIntegration.Noise 2 P₀} (W : ξ.Isonormal)

def ew (D : Flat.Probe) := white W D.data.o.asTest

theorem ew_integral (D : Flat.Probe) :
    W.toGaussianWhite.Integral (LevyIntegration.deterministic
      (fun y => D.phi ((coordinates 2).symm y))) (ew W D) := by
  have he := white_integral W D.data.o.asTest
  unfold test at he
  rw [D.kernel] at he
  exact he

variable [IsProbabilityMeasure P₀] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

/-- The mild PAM solution tested at multiple times converges to the
Gaussian heat convolution on one filtered white-noise space. -/
theorem flat_ew (D : ι → Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => mildObservation (D i) (N n) (α n) (β n))
      atTop (Joint.vector fun i => ew W (D i)) P P₀ := by
  apply realize W (B:=fun i => (D i).data.o.asTest) (fun i => future_flat (D i))
  unfold Joint.gram
  simp_rw [Flat.Probe.kernel]
  exact joint_mild D hN ha hb hβ h hg

/-- Simultaneous convergence of the normalized input noise and of the
solution. Both coordinates on the right are integrals against the same W. -/
theorem joint_white_ew (G : ι → Test 2) (hG : ∀ i, future (G i)) (D : κ → Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    {X : ι → (n : ℕ) → Ω n → ℝ}
    (hX : ∀ i n, IsIntegral (G i) (α n) (N n) (P n) (X i n)) :
    TendstoInDistribution
      (fun n => Joint.vector (Sum.elim (fun i => X i n)
        (fun j => mildObservation (D j) (N n) (α n) (β n))))
      atTop (Joint.vector (Sum.elim (fun i => white W (G i)) (fun j => ew W (D j)))) P P₀ := by
  let B : ι ⊕ κ → Test 2 := Sum.elim G (fun j => (D j).data.o.asTest)
  have hs : ∀ i, future (B i) := by
    rintro (i | j)
    · exact hG i
    · exact future_flat (D j)
  refine (realize W hs (joint_noise_mild G D hN ha hb hβ h hg hX)).congr
    (fun _ => EventuallyEq.rfl) ?_
  apply ae_of_all
  intro ω
  ext i
  cases i <;> rfl

end NonlinearEW.Transport
