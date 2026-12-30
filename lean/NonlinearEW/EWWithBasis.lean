import NonlinearEW.PAMIntegral
import NonlinearEW.WhiteEW

/-!
# From the stable Lévy integral to the Gaussian heat convolution

The stable intensity is α z^(-1-α) dz on z>0. The scale multiplies the
test, not the intensity. Only the solution carries β. All entry points
use the original Poisson sample. The target space can be separate.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open White Flat
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : LevyIntegration.Noise 2 P₀} (W : ξ.Isonormal)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, (P n).IsComplete]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

/-- The joint weak-coupling theorem with the noises and the mild equation
expressed using the two integration rules. Neither the prelimit integrals nor
the mild equation are additional hypotheses. -/
theorem levy_to_white (G : ι → Test 2) (hG : ∀ i, future (G i)) (D : κ → Flat.Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0)) :
    ∃ X : ι → (n : ℕ) → Ω n → ℝ,
      (∀ i n, (basis (hN n) (ha n) (hb n)).Extension
        (input (Ω n) (α n) (G i)) (X i n)) ∧
      (∀ n (t : ℝ≥0) (x : Fin 2 → ℝ),
        (basis (hN n) (ha n) (hb n)).Extension
          (integrand (α n) (β n) (N n) (t,x))
          (fun ω => predictableSolution (α n) (β n) (N n) (t,ω) x - 1)) ∧
      (∀ i, W.toGaussianWhite.Integral (LevyIntegration.deterministic (test (G i)))
        (white W (G i))) ∧
      (∀ j, W.toGaussianWhite.Integral (LevyIntegration.deterministic
        (fun y => (D j).phi ((coordinates 2).symm y))) (ew W (D j))) ∧
      TendstoInDistribution
        (fun n => Joint.vector (Sum.elim (fun i => X i n)
          (fun j => mildObservation (D j) (N n) (α n) (β n))))
        atTop (Joint.vector (Sum.elim (fun i => white W (G i)) (fun j => ew W (D j)))) P P₀ := by
  choose X hX using fun i n => input_pair (hN n) (ha n) (hb n) (hG i)
  refine ⟨X, ?_, ?_, fun i => white_integral W (G i), fun j => ew_integral W (D j),
    joint_white_ew W G hG D hN ha hb hβ h hg (fun i n => (hX i n).1)⟩
  · intro i n
    exact (LevyIntegration.Noise.extension_iff_integral
      (input_pred (hN n) (ha n) (hb n) (G i))).mpr (hX i n).2.1
  · intro n t x
    exact (mild_daniell (hN n) (ha n) (hb n) (by norm_num; linarith [hb n])
      (hβ n).le t x).2

end NonlinearEW.Transport
