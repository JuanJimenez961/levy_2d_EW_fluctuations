import NonlinearEW.OrderedAcceptanceRate

/-!
# Second-moment comparison of the block product

We compare the ordinary product with the product bearing an acceptance
weight in each factor. The estimate involves the first and second
power sums of the variances only.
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

open NonlinearEW.Positive (pointCorrection)

lemma exp_soft {a b d e : ℝ} (ha : a ≤ d) (he : 0 ≤ e) (hb : a - b ≤ e) :
    exp a - exp b ≤ exp d * e := by
  rcases le_total a b with h | h
  · exact (sub_nonpos.mpr (exp_le_exp.mpr h)).trans (mul_nonneg (exp_pos d).le he)
  exact (exp_gap h ha).trans (mul_le_mul_of_nonneg_left hb (exp_pos d).le)

namespace Plan
variable (p : Plan G D c)

def mixed := p.varianceTotal + (p.mesh.c+1) * p.varianceTotal + p.squareTotal + c⁻¹

def squareCost := |pointCorrection G p.schedule.slack 1 (minimumCap 1 G)| +
  exp p.budget * p.varianceTotal + 2 * (exp p.budget * p.mixed)

end Plan

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

def factor (w : ℝ) := vProduct P (r.Z hN) w (length (2-α))

theorem factor_upper {w : ℝ} (hw : 0 ≤ w) :
    r.factor hN w ≤ exp (w * r.total hN) := by
  have hp : 0 < r.factor hN w := by
    unfold factor vProduct
    exact Finset.prod_pos fun _ _ =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw (v_nn ..))
  exact (Real.log_le_iff_le_exp hp).mp
    (variance_control (r.centered hN) hw _).2

theorem factor_defect {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    exp (w * r.total hN) - r.factor hN w ≤ exp p.budget * r.squares hN := by
  have hd := (mul_le_of_le_one_left (r.total_nn hN) hw.2).trans (r.total_budget hN)
  unfold total at hd ⊢
  rw [Finset.mul_sum] at hd ⊢
  refine (product_defect (a:=fun i => w * v P (r.Z hN i)) (fun _ => mul_nonneg hw.1 (v_nn ..))
    _ hd).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (exp_pos _).le)
  intro i _
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hw.1 hw.2)

theorem product_upper :
    r.factor hN 1 - exp (potential κ) ≤
      exp p.budget * p.varianceTotal * costScale κ (2-α) := by
  have h := r.factor_upper hN zero_le_one
  rw [one_mul] at h
  rw [mul_assoc]
  have he := (neg_le_abs _).trans (r.total_error hN)
  exact (sub_le_sub_right h _).trans (exp_soft (r.total_budget hN)
    (mul_pos p.varianceTotal_pos r.costScale_pos).le (by linarith))

theorem factor_loss :
    potential κ - p.weight (2-α) * r.total hN ≤
      p.varianceTotal * costScale κ (2-α) +
      (p.mesh.c+1)*p.varianceTotal * costScale κ (2-α) := by
  have h := (le_abs_self _).trans (r.total_error hN)
  linarith [r.weight_error hN]

theorem weighted_upper :
    exp (potential κ) - p.accept (2-α) * r.factor hN (p.weight (2-α)) ≤
      exp p.budget * p.mixed * costScale κ (2-α) := by
  let w := p.weight (2-α)
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨(p.weight_pos _).le,p.weight_le _⟩
  have hu := (r.factor_upper hN hw.1).trans (exp_le_exp.mpr
    ((mul_le_of_le_one_left (r.total_nn hN) hw.2).trans (r.total_budget hN)))
  have h₁ := exp_soft r.potential_budget
    (add_nonneg (mul_pos p.varianceTotal_pos r.costScale_pos).le
      (mul_pos (mul_pos (add_pos p.mesh.c_pos zero_lt_one) p.varianceTotal_pos) r.costScale_pos).le)
    (r.factor_loss hN)
  have h₂ := (r.factor_defect hN hw).trans
    (mul_le_mul_of_nonneg_left (r.squares_le hN) (exp_pos _).le)
  have h₃ := (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (p.accept_le (2-α)))).trans
    (mul_le_mul_of_nonneg_right r.accept_error (exp_pos _).le)
  change exp (potential κ) - p.accept (2-α) * r.factor hN w ≤ _
  unfold Plan.mixed
  dsimp only [w] at h₂ h₃ ⊢
  linarith

include r in
theorem correction :
    secondError κ (minimumCap 1 G) (2-α) 1 G p.schedule.slack - exp (potential κ) ≤
      |pointCorrection G p.schedule.slack 1 (minimumCap 1 G)| * costScale κ (2-α) := by
  rw [secondError,U,potential,add_sub_cancel_left,mul_assoc]
  exact mul_le_mul (le_abs_self _) r.costScale_ge (mul_pos r.strength r.pos).le (abs_nonneg _)

end Run
end Rate
end NonlinearEW.Ordered
