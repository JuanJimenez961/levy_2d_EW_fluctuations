import StablePAM.Noise.DeterministicStableLaw
import NonlinearEW.AnalysisImports

/-!
# The stable symbol at the Gaussian endpoint

The base noise used in `StablePAM` has mark density α z^(-1-α).
The normalized integral in the manuscript has density (2-α) z^(-1-α).
We scale the *integrand* by the positive real root of (2-α)/α.
-/
open MeasureTheory ProbabilityTheory Filter StablePAM
open scoped Topology
noncomputable section
namespace NonlinearEW

def noiseScale (α : ℝ) : ℝ := ((2 - α) / α) ^ α⁻¹

theorem noiseScale_pos {α : ℝ} (ha : 1 < α) (hb : α < 2) : 0 < noiseScale α :=
  Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hb) (by linarith)) _

theorem noiseScale_pow {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    noiseScale α ^ α = (2 - α) / α :=
  Real.rpow_inv_rpow (div_nonneg (sub_nonneg.mpr hb.le) (by linarith)) (by linarith)

def symbol (α u : ℝ) : ℂ :=
  (((2 - α) / α : ℝ) : ℂ) * ((stableNormalization α : ℂ) * standardStableExponent α u)

theorem symbol_integral {α : ℝ} (ha : 1 < α) (hb : α < 2) (u : ℝ) :
    symbol α u = (((2 - α) / α : ℝ) : ℂ) *
     ∫ z : ℝ, Complex.exp (((u*z : ℝ) : ℂ)*Complex.I) - 1 -
       ((u*z : ℝ) : ℂ)*Complex.I ∂levyMeasure α := by
  rw [symbol, integral_stable_jump_char ha hb, normalized_standardStableExponent ha hb]

/-- The gamma recurrence removes the apparent pole at two. -/
theorem symbol_formula {α : ℝ} (ha : 1 < α) (hb : α < 2) (u : ℝ) :
    symbol α u =
    ((Real.Gamma (2-α+1) / (α * (α-1)) : ℝ) : ℂ) *
        (-((u:ℂ)*Complex.I))^(α:ℂ) := by
  rw [symbol, normalized_standardStableExponent ha hb, ← mul_assoc, ← Complex.ofReal_mul,
    Real.Gamma_add_one (sub_pos.mpr hb).ne']
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A limit along every sequence from below. No exclusion of frequency zero. -/
theorem tendsto_symbol {α : ℕ → ℝ} (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
    (h : Tendsto α atTop (𝓝 2)) (u : ℝ) :
    Tendsto (fun n => symbol (α n) u) atTop (𝓝 (-((u:ℂ)^2) / 2)) := by
  have h₁ : Tendsto (fun n => 2 - α n + 1) atTop (𝓝 (1 : ℝ)) := by
    simpa using (h.const_sub (2 : ℝ)).add_const (1 : ℝ)
  have hG : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun m => by norm_cast; simp)).continuousAt
  have h₂ : Tendsto (fun n => Real.Gamma (2 - α n + 1) / (α n * (α n - 1)))
      atTop (𝓝 (1/2 : ℝ)) := by
    simpa only [Real.Gamma_one, show (2 : ℝ) * (2 - 1) = 2 by norm_num] using!
      (hG.tendsto.comp h₁).div (h.mul (h.sub_const 1)) (by norm_num)
  have hc : Tendsto (fun n => (α n : ℂ)) atTop (𝓝 (2:ℂ)) := by
    simpa using h.ofReal
  have hp := hc.const_cpow (a := -((u:ℂ)*Complex.I)) (Or.inr (by norm_num))
  simp_rw [fun n => symbol_formula (ha n) (hb n) u]
  convert h₂.ofReal.mul hp using 2
  rw [Complex.cpow_ofNat, neg_sq, mul_pow, Complex.I_sq]
  push_cast
  ring

end NonlinearEW
