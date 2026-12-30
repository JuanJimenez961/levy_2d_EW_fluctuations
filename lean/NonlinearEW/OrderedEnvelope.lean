import NonlinearEW.OrderedApproach

/-!
# Bounds on the variance and fourth moment across blocks

The largest scale controls every block. Since the kernel order is fixed,
its leading variance tends to zero, as does the additional fourth-moment
term coming from fixed inserted atoms.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (Plane Setup Control Slab area strictMass totalMass fixedUpper fromLog)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat blockTerm Arrangement.layer Arrangement.patch
variable {α β κ τ M L a t b K d : ℝ}
  {n k l i j m J : ℕ} {x : Plane} {s r : ℝ} {F : Path Plane → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
  (h : Arrangement α β κ t M K b) (hN : SatisfiesMecke N P (intensity 2 α))
open Real
open NonlinearEW.Positive (zParam)

def maxSecond (α κ t M K b : ℝ) (m : ℕ) :=
  K/(4*π) * totalMass m (localLambda α κ t) M (2-α) b

def maxRatio (α κ t M K b : ℝ) (m : ℕ) :=
  1920^m * (maxSecond α κ t M K b m +
    fixedUpper (localLambda α κ t) M (2-α) b (endBound K) m)

lemma local_z_nonneg (hτ : 0 < a) (hk : 0 < κ) (hm : 0 < M) (α : ℝ) :
    0 ≤ zParam (localLambda α κ a) M (2-α) :=
  div_nonneg (mul_nonneg (localLambda_pos α hk hτ).le (Real.rpow_nonneg hm.le _)) (by positivity)

lemma local_z_mono (ha : 0 < a) (hat : a ≤ t)
    (hk : 0 < κ) (hm : 0 < M) (hα : α < 2) :
    zParam (localLambda α κ a) M (2-α) ≤ zParam (localLambda α κ t) M (2-α) := by
  have hτ := sub_pos.mpr hα
  unfold zParam localLambda
  gcongr

lemma totalMass_mono (ha : 0 < a) (hat : a ≤ t)
    (hk : 0 < κ) (hm : 0 < M) (hα : α < 2) (b : ℝ) (m : ℕ) :
    totalMass m (localLambda α κ a) M (2-α) b ≤
      totalMass m (localLambda α κ t) M (2-α) b := by
  have hτ := sub_pos.mpr hα
  have hz := local_z_nonneg ha hk hm α
  unfold totalMass
  apply Finset.sum_le_sum
  intro i _
  have hd := Positive.d_nonneg (i+1)
  unfold strictMass
  gcongr
  exact local_z_mono ha hat hk hm hα

lemma fixedUpper_mono_time (ha : 0 < a) (hat : a ≤ t)
    (hk : 0 < κ) (hm : 0 < M) (hα : α < 2) (b H : ℝ) (m : ℕ) :
    fixedUpper (localLambda α κ a) M (2-α) b H m ≤
      fixedUpper (localLambda α κ t) M (2-α) b H m := by
  have hz := local_z_nonneg ha hk hm α
  unfold fixedUpper
  gcongr
  exact local_z_mono ha hat hk hm hα

namespace Arrangement

theorem row_bounds (x : Plane) (m j : ℕ) :
    (K/(4*π) - sliceBound K * (m*fromLog (2-α) 1 b)) *
        localMass α κ t M K b m j ≤ v P (h.rowSum hN x m j) ∧
      v P (h.rowSum hN x m j) ≤ K/(4*π) * localMass α κ t M K b m j :=
  h.patch_bounds hN _ _ _

theorem row_max (x : Plane) (m j : ℕ) :
    v P (h.rowSum hN x m j) ≤ maxSecond α κ t M K b m :=
  (h.row_bounds hN x m j).2.trans (mul_le_mul_of_nonneg_left
    (totalMass_mono (scaleAt_pos h.horizon K j) (scaleAt_le h.horizon h.width j)
      h.strength h.cap_pos h.upper b m) (div_nonneg h.width (by positivity)))

theorem row_fourth (x : Plane) (m j : ℕ) :
    q P (h.rowSum hN x m j) ≤ maxRatio α κ t M K b m * v P (h.rowSum hN x m j) := by
  have ha := scaleAt_pos h.horizon K j
  have hb := scaleAt_le h.horizon h.width j
  refine (h.patch_fourth hN ha x m).trans ?_
  rw [maxRatio,mul_right_comm _ (_ + _)]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.row_max hN x m j)
    (fixedUpper_mono_time ha hb h.strength h.cap_pos h.upper _ _ _))
    (mul_nonneg (by positivity) (v_nn ..))

theorem sum_bounds (x : Plane) (m J : ℕ) :
    (K/(4*π) - sliceBound K * (m*fromLog (2-α) 1 b)) *
        (∑ j ∈ Finset.range J, localMass α κ t M K b m j) ≤
        (∑ j ∈ Finset.range J, v P (h.rowSum hN x m j)) ∧
      (∑ j ∈ Finset.range J, v P (h.rowSum hN x m j)) ≤
        K/(4*π) * ∑ j ∈ Finset.range J, localMass α κ t M K b m j := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => (h.row_bounds hN x m j).1,
    Finset.sum_le_sum fun j _ => (h.row_bounds hN x m j).2⟩

theorem sum_fourth (x : Plane) (m J : ℕ) :
    (∑ j ∈ Finset.range J, q P (h.rowSum hN x m j)) ≤
      maxRatio α κ t M K b m * ∑ j ∈ Finset.range J, v P (h.rowSum hN x m j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h.row_fourth hN x m j

end Arrangement
end NonlinearEW.Ordered
