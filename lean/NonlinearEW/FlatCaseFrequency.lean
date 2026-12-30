import NonlinearEW.FlatCaseThreshold
import NonlinearEW.CorrectionResult
import NonlinearEW.HeatVariance
import NonlinearEW.SharpUpper

/-!
# Characteristic functions and the sharp distance for signed tests

The error is expressed for the untruncated planar equation on its
constructed probability space. No mass or sign condition enters the
two-frequency argument. The lower bound requires only a nonzero L² norm.
-/
open MeasureTheory ProbabilityTheory StablePAM Filter LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.FlatCase
open NonlinearEW.White NonlinearEW.Sharp.Correction

variable {α β : ℕ → ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 0))

include ha hb hβ h hg

/-- First-order expansion at each positive frequency. -/
theorem frequency_expansion (D : Flat.Probe) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => frequencyError D ((P (α n)).map (observed (α n) (β n) D))
      (2-α n) (α n * β n ^ α n / (2-α n)^2) u) atTop (𝓝 0) :=
  real_expansion D (fun n => poisson (α n)) ha hb hβ h hg hu

/-- The two frequencies 1 and 2 give an explicit lower constant. -/
theorem frequency_lower (D : Flat.Probe) (hh : 0 < ∫ x, (D.h x)^2) :
    0 < frequencyGap D ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (frequencyGap D * (2-α n + α n * β n ^ α n / (2-α n)^2)) ≤
        wassersteinOne ((P (α n)).map (observed (α n) (β n) D))
          ((Canonical.probability 2).map (V 0 D)) := by
  have hv : 0 < (D.data.o.asTest.variance:ℝ) := NNReal.coe_pos.mpr (Flat.variance_pos D hh)
  rw [V_zero]
  exact ⟨frequencyGap_pos D hv, lower_bound D (fun n => poisson (α n)) ha hb hβ h hg hv⟩

/-- Two-sided order for any nonzero bounded integrable Borel test, including
a sign-changing test with integral zero. Both constants are independent of
the sequence of indices and couplings. -/
theorem signed_rate (D : Flat.Probe) (hh : 0 < ∫ x, (D.h x)^2) :
    0 < frequencyGap D ∧ ∀ᶠ n in atTop,
      let B := 2-α n + α n * β n ^ α n / (2-α n)^2
      let d := wassersteinOne ((P (α n)).map (observed (α n) (β n) D))
        ((Canonical.probability 2).map (V 0 D))
      ENNReal.ofReal (frequencyGap D * B) ≤ d ∧ d ≤ ENNReal.ofReal (Sharp.upperConst D * B) := by
  obtain ⟨hc,hl⟩ := frequency_lower ha hb hβ h hg D hh
  have hu := Sharp.eventual_upper D (fun n => poisson (α n)) ha hb hβ h hg
    (Flat.variance_pos D hh)
  refine ⟨hc,?_⟩
  filter_upwards [hl,hu] with n l u
  refine ⟨l,?_⟩
  rw [V_zero]
  rw [Measure.map_congr (Flat.tested_mild_eq D (poisson (α n)) (ha n) (hβ n).le)] at u
  exact u

end NonlinearEW.FlatCase
