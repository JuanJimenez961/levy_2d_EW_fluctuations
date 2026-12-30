import NonlinearEW.OrderedUnitBlock

/-!
# Uniform control of the accumulated variance

The main errors sum against the geometric weight κ exp(-jτ) τ.
In particular all error estimates retain the factor κ even when the
strength tends to zero with τ.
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

namespace Plan
variable (p : Plan G D c)

def budget := 2*p.bar*G

def varianceTotal := 2*p.bar

def squareTotal := 2*p.bar^2*G

lemma varianceTotal_pos : 0 < p.varianceTotal := mul_pos two_pos p.bar_pos
lemma squareTotal_pos : 0 < p.squareTotal := mul_pos (mul_pos two_pos (sq_pos_of_pos p.bar_pos)) p.range.1

lemma slope_le : slope G ≤ p.varianceTotal := by
  unfold varianceTotal bar
  linarith [p.variance_nn,slope_pos p.range]

end Plan

def costScale (κ τ : ℝ) := κ * smallScale τ

namespace Run
variable (r : Run p α β κ)
    (hN : SatisfiesMecke N P (intensity 2 α))

include r in
theorem costScale_pos : 0 < costScale κ (2-α) := mul_pos r.strength r.scale_pos

include r in
theorem costScale_ge : κ*(2-α) ≤ costScale κ (2-α) := mul_le_mul_of_nonneg_left r.step r.strength.le

include r in
theorem costScale_le : costScale κ (2-α) ≤ G :=
  (mul_le_of_le_one_right r.strength.le r.small.step).trans r.upper

include r in
theorem potential_budget : potential κ ≤ p.budget :=
  (potential_le r.inside).trans ((speed_le p.range r.strength r.upper).trans
    (mul_le_mul p.slope_le r.upper r.strength.le p.varianceTotal_pos.le))

def total := ∑ j ∈ Finset.range (length (2-α)), v P (r.Z hN j)

def squares := ∑ j ∈ Finset.range (length (2-α)), v P (r.Z hN j)^2

lemma total_nn : 0 ≤ r.total hN := Finset.sum_nonneg fun _ _ => v_nn ..

lemma squares_nn : 0 ≤ r.squares hN := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem total_le : r.total hN ≤ p.varianceTotal * κ := by
  refine (Finset.sum_le_sum fun i hi => r.variance_bound hN i (Finset.mem_range.mp hi)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (attenuate_sum r.strength r.pos r.one.le _) p.bar_pos.le).trans_eq
    (by unfold Plan.varianceTotal; ring)

theorem total_budget : r.total hN ≤ p.budget :=
  (r.total_le hN).trans (mul_le_mul_of_nonneg_left r.upper p.varianceTotal_pos.le)

theorem squares_le : r.squares hN ≤ p.squareTotal * costScale κ (2-α) := by
  have hu (i : ℕ) (hi : i < length (2-α)) :
      v P (r.Z hN i) ≤ p.bar * costScale κ (2-α) :=
    (r.variance_bound hN i hi).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (attenuate_le r.strength.le r.pos.le _) r.pos.le).trans
        r.costScale_ge) p.bar_pos.le)
  calc
    _ ≤ ∑ i ∈ Finset.range (length (2-α)), p.bar * costScale κ (2-α) * v P (r.Z hN i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hu _ (Finset.mem_range.mp hi)) (v_nn ..)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (r.total_budget hN)
        (mul_pos p.bar_pos r.costScale_pos).le).trans_eq
        (by unfold Plan.budget Plan.squareTotal; ring)

theorem total_error :
    |potential κ - r.total hN| ≤ p.varianceTotal * costScale κ (2-α) := by
  let f (i : ℕ) := speed (attenuate κ (2-α) i)*(2-α)
  have he : |(∑ i ∈ Finset.range (length (2-α)), f i) - r.total hN| ≤
      2*p.varianceCost * costScale κ (2-α) := by
    unfold total
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hf (i : ℕ) (hi : i ∈ Finset.range (length (2-α))) :
        |f i - v P (r.Z hN i)| ≤
          p.varianceCost * smallScale (2-α) * (attenuate κ (2-α) i * (2-α)) := by
      rw [abs_sub_comm]
      exact r.variance_error hN i (Finset.mem_range.mp hi)
    refine (Finset.sum_le_sum hf).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (attenuate_sum r.strength r.pos r.one.le _)
      (mul_nonneg p.variance_nn r.scale_pos.le)).trans_eq (by unfold costScale; ring)
  have hb := (riemann p.range r.strength r.upper r.pos).trans
    (mul_le_mul_of_nonneg_left r.costScale_ge (slope_pos p.range).le)
  refine (abs_sub_le _ _ _).trans ((add_le_add hb he).trans ?_)
  unfold Plan.varianceTotal Plan.bar
  linarith [mul_pos (slope_pos p.range) r.costScale_pos]

include r in
lemma blockCost_sum :
    ∑ _i ∈ Finset.range (length (2-α)), p.blockCost κ (2-α) ≤
      2*p.normalCost * √(costScale κ (2-α)) := by
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Plan.blockCost]
  calc
    _ = p.normalCost * ((length (2-α):ℝ)*(2-α)^2) * √(κ*(2-α)) := by ring
    _ ≤ _ := by
      rw [mul_comm 2 p.normalCost]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (length_bound r.pos r.small.log r.small.step) p.normalCost_pos.le)
        (Real.sqrt_le_sqrt r.costScale_ge) (Real.sqrt_nonneg _)
        (mul_pos p.normalCost_pos two_pos).le

end Run
end Rate
end NonlinearEW.Ordered
