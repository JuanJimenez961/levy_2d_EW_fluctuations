import NonlinearEW.FlatCase
import NonlinearEW.PositiveSpatialNormal
import NonlinearEW.OrderedStrongFlat

/-! The common white noise limit, the converse, sharp distance bounds and escape. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.FlatCase

open NonlinearEW.White NonlinearEW.StrongSpace NonlinearEW.Sobolev
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions

variable {α β : ℕ → ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))

theorem V_zero (D : Flat.Probe) :
    (Canonical.probability 2).map (V 0 D) = gaussianReal 0 (Sharp.variance D) := by
  rw [(V_law 0 D).map_eq]
  simp [Positive.sigma,Positive.variance,Positive.density]

include ha hb hβ h

/-- Convergence of the normalized noise and the solution together at
vanishing coupling. All limiting integrals use the same white noise. -/
theorem joint {ι κ : Type*} [Countable ι] [Countable κ]
    {T : ι → ℝ} {q r : ℝ} (hl : Tendsto (fun n => β n / (2-α n)) atTop (𝓝 0))
    (hq : 3/2 < q) (hr : 0 < r) (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ω (α n) → JointState ι κ q r) (Y : Canonical.Ω 2 → JointState ι κ q r),
      (∀ n, JointSample (N (α n)) (P (α n)) (α n) (β n) hq ht D (X n)) ∧ Measurable Y ∧
      (∀ c, jointRead c ∘ Y =ᵐ[Canonical.probability 2]
        Transport.white (Canonical.W 2) (Combined.kernel ht D c)) ∧
      (∀ᵐ ω ∂Canonical.probability 2, ∀ i, ¬ SquareLocal ((Y ω).2.1 i).action) ∧
      TendstoInDistribution X atTop Y (fun n => P (α n)) (Canonical.probability 2) :=
  joint_driven (fun n => poisson (α n)) ha hb hβ h ((Flat.weak_iff ha hb hβ h).mpr hl)
    hq hr ht D (Canonical.W 2)

/-- The sharp theorem with EW as the target. The probability spaces are
fixed by the construction. Tightness and escape use the extra condition on a. -/
theorem sharp (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hm : 0 < ∫ x, D.h x) :
    let Y := fun n => observed (α n) (β n) D
    let G := fun n => α n * β n ^ α n / (2-α n)^2
    (Tendsto (fun n => (α n * β n ^ α n / (2-α n)) ^ (α n)⁻¹) atTop (𝓝 0) →
      (IsTightMeasureSet (range (fun n => (P (α n)).map (Y n))) ↔ Threshold.below G) ∧
      (Threshold.above G → ∀ R : ℝ, 0 < R →
        Tendsto (fun n => (P (α n)).real {ω | |Y n ω| ≤ R}) atTop (𝓝 0))) ∧
    (TendstoInDistribution Y atTop (V 0 D) (fun n => P (α n)) (Canonical.probability 2) ↔
      Tendsto G atTop (𝓝 0)) ∧
    (Tendsto G atTop (𝓝 0) → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      let rate := 2-α n + G n
      let distance := wassersteinOne ((P (α n)).map (Y n)) ((Canonical.probability 2).map (V 0 D))
      ENNReal.ofReal (c*rate) ≤ distance ∧ distance ≤ ENNReal.ofReal (C*rate)) := by
  obtain ⟨h₁,_,h₃⟩ := Companion.sharp (fun n => poisson (α n)) ha hb hβ h D hn hm
  refine ⟨h₁,?_,?_⟩
  · have he := ew_iff ha hb hβ h (g:=0) ⟨le_rfl,Positive.critical_pos⟩ D hn hm
    rw [zero_div,Real.sqrt_zero] at he
    exact he.trans (Flat.weak_iff ha hb hβ h).symm
  · rw [V_zero]
    exact h₃

end NonlinearEW.FlatCase
