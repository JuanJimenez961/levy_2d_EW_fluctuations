import NonlinearEW.OrderedStripCross

/-!
# Effective strengths along the logarithmic clock

Choosing the number of blocks as the ceiling of log(1/τ)/τ keeps
all block strengths above the polynomial cutoff and the remaining
strength below κτ.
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

def length (τ : ℝ) := ⌈ell τ / τ⌉₊
def attenuate (κ τ : ℝ) (j : ℕ) := κ * exp (-((j:ℝ)*τ))

lemma attenuate_zero (κ τ : ℝ) : attenuate κ τ 0 = κ := by simp [attenuate]

lemma attenuate_step (κ τ : ℝ) (j : ℕ) :
    attenuate κ τ (j+1) = attenuate κ τ j * exp (-τ) := by
  rw [attenuate,attenuate,Nat.cast_succ,add_mul,one_mul,neg_add,exp_add,mul_assoc]

lemma attenuate_local (α κ : ℝ) (j : ℕ) :
    localLambda α κ (scaleAt 1 0 j) = attenuate κ (2-α) j := by
  rw [localLambda,scaleAt,one_mul,zero_add,neg_one_mul,← exp_mul,attenuate,neg_mul]

lemma attenuate_pos (hκ : 0 < κ) (τ : ℝ) (j : ℕ) : 0 < attenuate κ τ j :=
  mul_pos hκ (exp_pos _)

lemma attenuate_le (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (j : ℕ) : attenuate κ τ j ≤ κ :=
  mul_le_of_le_one_right hκ (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hτ)))

lemma attenuate_lower (hκ : 0 ≤ κ) (hτ : 0 < τ) (hj : j < length τ) :
    κ*τ ≤ attenuate κ τ j := by
  have hs := (lt_div_iff₀ hτ).mp (Nat.lt_ceil.mp hj)
  exact mul_le_mul_of_nonneg_left ((Positive.exp_neg_ell hτ).symm.trans_le
    (exp_le_exp.mpr (neg_le_neg hs.le))) hκ

lemma attenuate_tail (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    attenuate κ τ (length τ) ≤ κ*τ := by
  have hs : ell τ ≤ (length τ : ℝ)*τ := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  exact mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (neg_le_neg hs)).trans_eq (Positive.exp_neg_ell hτ)) hκ

lemma attenuate_floor (hc : 0 < c) (hτ : 0 < τ) (hl : c * τ^D ≤ κ)
    (hj : j < length τ) : c * τ^(D+1) ≤ attenuate κ τ j := by
  rw [Real.rpow_add hτ,Real.rpow_one,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hl hτ.le).trans
    (attenuate_lower ((mul_pos hc (Real.rpow_pos_of_pos hτ D)).le.trans hl) hτ hj)

lemma length_bound (hτ : 0 < τ) (hl : 1 ≤ ell τ) (hs : smallScale τ ≤ 1) :
    (length τ:ℝ) * τ^2 ≤ 2 := by
  have h := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hl) hτ.le)).le (sq_nonneg τ)
  rw [add_mul,one_mul,sq τ,← mul_assoc (ell τ/τ),div_mul_cancel₀ _ hτ.ne'] at h
  have hu := (Positive.smallScale_ge hτ.le hl).trans hs
  rw [length,sq]
  unfold smallScale at hs
  exact h.trans (by nlinarith)

lemma attenuate_sum (hκ : 0 < κ) (hτ : 0 < τ) (hs : τ ≤ 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, attenuate κ τ j * τ ≤ 2*κ := by
  have ht : τ ≤ 2*(1-exp (-τ)) := by
    rw [exp_neg]
    have hx := Real.add_one_le_exp τ
    have hn : (exp τ)⁻¹ ≤ 1-τ/2 := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp τ)]
      exact (show 1 ≤ (τ+1)*(1-τ/2) by nlinarith).trans
        (mul_le_mul_of_nonneg_right hx (by linarith))
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range J, 2 * (attenuate κ τ j - attenuate κ τ (j+1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [attenuate_step]
      exact (mul_le_mul_of_nonneg_left ht (attenuate_pos hκ τ j).le).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_range_sub',attenuate_zero]
      linarith [attenuate_pos hκ τ J]

end Rate
end NonlinearEW.Ordered
