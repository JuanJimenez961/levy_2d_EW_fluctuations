import NonlinearEW.PositiveObservationError
import NonlinearEW.PositiveLipLimit

/-!
# Wasserstein and deterministic conversions for the uniform estimates
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}


theorem gaussian_distance {X : Ω → ℝ} {a C : ℝ}
    (hi : Integrable X P) (ha : 0 ≤ a)
    (h : ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      |(∫ ω, f (X ω) ∂P) - target (√a) f| ≤ C) :
    wassersteinOne (P.map X) (gaussianReal 0 a.toNNReal) ≤ ENNReal.ofReal C := by
  have hm := hi.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  apply wassersteinOne_le_of_lipschitz
    ((integrable_map_measure measurable_id.aestronglyMeasurable hm).mpr hi) (gaussian_int _)
  intro f hf
  rw [integral_map hm hf.continuous.aestronglyMeasurable,
    ← target_gaussian hf.continuous.measurable,Real.coe_toNNReal _ ha]
  exact h f hf

/-- The manuscript's `τ ℓτ` with `ℓτ = 1 + log (1/τ)`. -/
def logScale (τ : ℝ) := τ * (1 + Real.log (1/τ))

theorem logScale_eq (τ : ℝ) : logScale τ = τ + smallScale τ := by
  rw [logScale,one_div,Real.log_inv,smallScale,ell,mul_add,mul_one]

theorem Ready.small (r : Ready x α β κ L T G ρ K c₀) : smallScale (2-α) ≤ 1 := by
  have he : 1 ≤ scaleCost c₀ D := le_add_of_nonneg_left (add_nonneg (abs_nonneg _) x.d)
  exact (le_mul_of_one_le_left r.tuned.step.le he).trans r.scale.2

theorem Ready.tau_one (r : Ready x α β κ L T G ρ K c₀) : 2-α ≤ 1 :=
  (smallScale_ge r.setup.tau.le r.tuned.log).trans r.small

theorem Ready.logScale_pos (r : Ready x α β κ L T G ρ K c₀) : 0 < logScale (2-α) := by
  rw [logScale_eq]
  exact add_pos r.setup.tau r.tuned.step

theorem Ready.power_le (r : Ready x α β κ L T G ρ K c₀) (he : 1 ≤ E) :
    (2-α)^E ≤ √(smallScale (2-α)) := by
  have ha := Real.rpow_le_rpow_of_exponent_ge r.setup.tau r.tau_one he
  rw [Real.rpow_one] at ha
  exact (ha.trans (smallScale_ge r.setup.tau.le r.tuned.log)).trans (Real.le_sqrt_of_sq_le
    (by nlinarith [r.tuned.step,r.small]))

theorem v_to_abs {X : Ω → ℝ} (hi : MemLp X 2 P) (hA : 0 ≤ A) (hs : 0 < s)
    (hv : Normal.v P X ≤ A*s) :
    (∫ ω, |X ω| ∂P) ≤ (√A + 1) * √s := by
  refine integrable_abs_from_v hi (by positivity) (hv.trans ?_)
  rw [mul_pow,Real.sq_sqrt hs.le]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt hA,Real.sqrt_nonneg A]) hs.le

theorem four_terms {a b c d h i j k s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (ht : t ≤ √s)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h₁ : |a-b| ≤ h*s) (h₂ : |b-c| ≤ i*√s) (h₃ : |c-d| ≤ j*√s + k*t) :
    |a-d| ≤ (h+i+j+k)*√s := by
  have h₄ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (show s^2 ≤ s by nlinarith)) hh
  have h₅ := mul_le_mul_of_nonneg_left ht hk
  have h₆ := abs_sub_le a b d
  have h₇ := abs_sub_le b c d
  linarith

end NonlinearEW.Positive
