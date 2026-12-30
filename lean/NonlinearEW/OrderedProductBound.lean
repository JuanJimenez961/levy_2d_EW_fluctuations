import NonlinearEW.OrderedVarianceSum

/-!
# Gaussian replacement on the logarithmic array

The sum of the individual Wasserstein errors is bounded using
Jτ² ≤ 2. The Euler error uses the sum of squared variances.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (A C U critical radius variance density ell smallScale minimumCap
  subcritical Schedule Mesh Ready Region)
variable {G D c t s b τ α β κ M : ℝ} {i j m J : ℕ}
open NonlinearEW.Positive (area costFactor)
open NonlinearEW.Positive.Normal (v v_nn Centered normalConstant normalConstant_pos)
open IndependentArray (logLaw)
variable {p : Plan G D c}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]


def majorant (a : ℝ) := √|a| + 1

lemma majorant_pos (a : ℝ) : 0 < majorant a := by unfold majorant; positivity

lemma majorant_sq (a : ℝ) : a ≤ majorant a ^ 2 := by
  unfold majorant
  nlinarith [le_abs_self a,Real.sq_sqrt (abs_nonneg a),Real.sqrt_nonneg |a|]

lemma majorant_rate (a : ℝ) (ht : 0 ≤ t) : a*t ≤ (majorant a * √t)^2 := by
  rw [mul_pow,Real.sq_sqrt ht]
  exact mul_le_mul_of_nonneg_right (majorant_sq a) ht

namespace Plan
variable (p : Plan G D c)

def common := exp p.budget * (p.varianceTotal + p.squareTotal)

def replacement := exp p.budget * (2*p.normalCost) + majorant p.common + majorant p.common

theorem replacement_pos : 0 < p.replacement :=
  add_pos (add_pos (mul_pos (exp_pos _) (mul_pos two_pos p.normalCost_pos)) (majorant_pos _))
    (majorant_pos _)

end Plan

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

def product := productOf (r.Z hN) (length (2-α))

theorem product_L2 : MemLp (r.product hN) 2 P :=
  (indep_product (r.centered hN) (r.independent hN) _).1

theorem product_rule :
    LipCost P (r.product hN) (gaussianReal 0 1) (logLaw (potential κ))
      (p.replacement * √(costScale κ (2-α))) := by
  have h₁ := majorant_rate p.common r.costScale_pos.le
  rw [Plan.common,mul_assoc,add_mul] at h₁
  have h₂ : exp p.budget * r.squares hN ≤
      (majorant p.common * √(costScale κ (2-α)))^2 := by
    refine le_trans ?_ h₁
    exact mul_le_mul_of_nonneg_left ((r.squares_le hN).trans (le_add_of_nonneg_left
      (mul_pos p.varianceTotal_pos r.costScale_pos).le)) (exp_pos _).le
  have h₃ : exp p.budget * |potential κ - r.total hN| ≤
      (majorant p.common * √(costScale κ (2-α)))^2 := by
    refine le_trans ?_ h₁
    exact mul_le_mul_of_nonneg_left ((r.total_error hN).trans (le_add_of_nonneg_right
      (mul_pos p.squareTotal_pos r.costScale_pos).le)) (exp_pos _).le
  have h := product_cost (r:=fun _ => p.blockCost κ (2-α)) (length (2-α))
    (r.centered hN) (r.independent hN) (fun _ _ => p.blockCost_nn _ _) (r.block_law hN)
    (r.total_budget hN) (potential_pos r.inside).le r.potential_budget
    (mul_pos (majorant_pos p.common) (Real.sqrt_pos_of_pos r.costScale_pos)) h₂ h₃
  refine h.mono ?_
  have he := mul_le_mul_of_nonneg_left r.blockCost_sum (exp_pos p.budget).le
  unfold Plan.replacement
  linarith

end Run
end Rate
end NonlinearEW.Ordered
