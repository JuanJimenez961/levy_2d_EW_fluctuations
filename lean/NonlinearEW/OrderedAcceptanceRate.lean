import NonlinearEW.OrderedProductBound

/-!
# Acceptance probabilities for a growing number of blocks

At the first retained vertex the loss must be controlled without
a variance factor. The polynomial lower bound for κ is used here.
At each subsequent vertex the summed variance supplies this factor.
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


lemma half_exp_ge (ht : 0 ≤ t) : t ≤ exp (t/2) := by
  rw [show t/2 = t/4 + t/4 by ring,exp_add,← sq]
  exact (show t ≤ (t/4+1)^2 by nlinarith [sq_nonneg (t/4-1)]).trans
    (sq_le_sq₀ (by positivity) (exp_pos _).le |>.mpr (Real.add_one_le_exp _))

namespace Plan
variable (p : Plan G D c)

def accept (τ : ℝ) := passRate τ (p.mesh.margin τ)
def weight (τ : ℝ) := (p.accept τ) ^ p.mesh.orders τ

theorem accept_pos (τ : ℝ) : 0 < p.accept τ := passRate_pos ..
theorem accept_le (τ : ℝ) : p.accept τ ≤ 1 := passRate_le ..
theorem weight_pos (τ : ℝ) : 0 < p.weight τ := pow_pos (p.accept_pos τ) _
theorem weight_le (τ : ℝ) : p.weight τ ≤ 1 :=
  pow_le_one₀ (p.accept_pos τ).le (p.accept_le τ)

theorem Q_lower : D + 1 ≤ p.mesh.Q := by
  have h := mul_nonneg (add_nonneg p.mesh.c_pos.le zero_le_one) (log_nonneg p.mesh.base)
  unfold Mesh.Q
  linarith [p.mesh.P_pos]

theorem accept_error (hτ : 0 < τ) (hℓ : 1 ≤ ell τ) :
    1 - p.accept τ ≤ τ^(D+1) := by
  have hl := zero_lt_one.trans_le hℓ
  have hh := (mul_le_mul_of_nonneg_right p.Q_lower hl.le).trans
    (half_exp_ge (mul_pos p.mesh.Q_pos hl).le)
  rw [accept,passRate,sub_sub_cancel,markLimit,mul_comm 2,← div_div,p.mesh.margin_div hτ,
    Real.rpow_def_of_pos hτ,exp_le_exp]
  unfold ell at hh ⊢
  linarith

theorem weight_error (hτ : 0 < τ) (hℓ : 1 ≤ ell τ) :
    1 - p.weight τ ≤ (p.mesh.c+1) * smallScale τ := by
  refine le_trans ?_ (p.mesh.mask_bound hτ hℓ)
  have h := one_add_mul_le_pow
    (show -2 ≤ p.accept τ - 1 by linarith [p.accept_pos τ]) (p.mesh.orders τ)
  rw [add_sub_cancel] at h
  unfold weight accept passRate markLimit Positive.maskLoss at *
  linarith

end Plan

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

include r in
theorem accept_error : 1 - p.accept (2-α) ≤ c⁻¹ * costScale κ (2-α) := by
  refine (p.accept_error r.pos r.small.log).trans ?_
  rw [Real.rpow_add r.pos,Real.rpow_one,le_inv_mul_iff₀ p.lower,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right r.power r.pos.le).trans r.costScale_ge

theorem weight_error :
    (1 - p.weight (2-α)) * r.total hN ≤
      (p.mesh.c + 1) * p.varianceTotal * costScale κ (2-α) := by
  have hp := add_pos p.mesh.c_pos zero_lt_one
  exact (mul_le_mul (p.weight_error r.pos r.small.log) (r.total_le hN)
    (r.total_nn hN) (mul_pos hp r.scale_pos).le).trans_eq (by unfold costScale; ring)

end Run
end Rate
end NonlinearEW.Ordered
