import NonlinearEW.ThresholdCriterion
import NonlinearEW.PositiveLimit

/-! The subcritical spatial limit and tightness for the predictable PAM. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Threshold
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator

open NonlinearEW.Thinning
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))




include hN hα h₂ hβ ht

/-- Gaussian Edwards--Wilkinson fluctuations of the predictable mild solution,
for arbitrary finite collections of bounded integrable spatial tests. -/
theorem joint_mild {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → Flat.Probe)
    {r : ℝ} (hr : r ∈ Ico 0 critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 r)) :
    TendstoInDistribution
      (fun n => Joint.vector fun i => Flat.mildObservation (D i) (N n) (α n) (β n))
      atTop id P (multivariateGaussian 0
        (Matrix.of fun i j => Positive.variance r * ∫ q, (D i).phi q * (D j).phi q)) := by
  refine (Positive.joint_limit D hN hα h₂ hβ ht hr hl).congr ?_ (EventuallyEq.rfl)
  intro n
  filter_upwards [ae_all_iff.mpr (fun i =>
    Flat.tested_mild_eq (D i) (hN n) (hα n) (hβ n).le)] with ω he
  ext i
  exact he i

theorem scalar_mild (D : Flat.Probe) {r : ℝ} (hr : r ∈ Ico 0 critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2 - α n)^2) atTop (𝓝 r)) :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 ((Positive.variance r).toNNReal * Sharp.variance D)) :=
  (Positive.scalar_limit D hN hα h₂ hβ ht hr hl).congr
    (fun n => Flat.tested_mild_eq D (hN n) (hα n) (hβ n).le) (EventuallyEq.rfl)

theorem spatial_sublimits (D : Flat.Probe) :
    sublimits D (fun n => g (α n) (strength (α n) (β n)))
      (fun n => law D (P n) (N n) (α n) (β n)) := by
  intro φ hφ r hr hl
  have he := Positive.scalar_limit (α:=α ∘ φ) (β:=β ∘ φ) D (fun n => hN (φ n))
    (fun n => hα (φ n)) (fun n => h₂ (φ n)) (fun n => hβ (φ n)) (ht.comp hφ) hr hl
  exact (law_iff D (P:=fun n => P (φ n)) (N:=fun n => N (φ n))
    (α:=α ∘ φ) (β:=β ∘ φ)).mpr he

theorem tight_of_below_mild (D : Flat.Probe)
    (hl : below (fun n => g (α n) (strength (α n) (β n)))) :
    IsTightMeasureSet (range (fun n =>
      (P n).map (Flat.mildObservation D (N n) (α n) (β n)))) := by
  rw [law_mild_range D hN hα hβ]
  exact tight_below (fun n => (g_pos (h₂ n) (strength_pos (hα n) (hβ n))).le)
    (spatial_sublimits hN hα h₂ hβ ht D) hl

end NonlinearEW.Threshold
