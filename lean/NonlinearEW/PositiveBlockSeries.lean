import NonlinearEW.PositiveBlocks
import NonlinearEW.PositiveTails

/-!
# The generating functions with a zero-height atom

Each zero height adds a nonempty ordinary block. The denominator is
controlled at finite order before passing to the full nonnegative
series. This avoids any subtraction of infinite masses.
-/
open MeasureTheory Set Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def enlargedC (z a : ℝ) := C z / (1 - a * C z)
def enlargedU (z a : ℝ) := U z / (1 - a * C z)

theorem enlargedC_nonneg {z a : ℝ} (hz : z ∈ Ioo 0 radius) (ha : a * C z < 1) :
    0 ≤ enlargedC z a := div_nonneg (C_pos hz).le (sub_nonneg.mpr ha.le)

theorem enlargedU_nonneg {z a : ℝ} (ha : a * C z < 1) :
    0 ≤ enlargedU z a := div_nonneg (U_pos _).le (sub_nonneg.mpr ha.le)

private theorem triangular_product (N : ℕ) (Q R : ℕ → ℝ≥0∞) :
    (∑ k ∈ range N, ∑ i ∈ range (k+1), Q i * R (k-i)) ≤
      (∑ i ∈ range N, Q i) * ∑ j ∈ range N, R j := by
  cases N with
  | zero => simp
  | succ n =>
    refine (triangle_le_square n (fun i j => Q i * R j)).trans (le_of_eq ?_)
    rw [sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

theorem block_rec_bound {P Q R : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ n, P n = Q n + a * ∑ i ∈ range n, Q i * R (n-1-i))
    (N : ℕ) :
    (∑ n ∈ range (N+1), P n) ≤
      (∑' n, Q n) * (1 + a * ∑ n ∈ range N, R n) := by
  have hQ (k : ℕ) : (∑ n ∈ range k, Q n) ≤ ∑' n, Q n :=
    sum_le_tsum _
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum, sum_range_succ' (f := fun n =>
      ∑ i ∈ range n, Q i * R (n-1-i)),range_zero,sum_empty,add_zero,mul_add,mul_one]
  refine add_le_add (hQ _) ?_
  simp only [Nat.add_sub_cancel]
  rw [mul_left_comm (∑' n, Q n)]
  exact mul_le_mul' le_rfl ((triangular_product N Q R).trans (mul_le_mul' (hQ _) le_rfl))

theorem weighted_block_rec {P Q : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : ∀ n, P n = Q n + a * ∑ i ∈ range n, Q i * augmentedFree a (n-1-i))
    (z : ℝ≥0∞) (k n : ℕ) :
    z ^ (n+k) * P n = z ^ (n+k) * Q n +
      a * ∑ i ∈ range n, (z ^ (i+k) * Q i) * (z ^ (n-1-i+1) * augmentedFree a (n-1-i)) := by
  rw [h,mul_add,mul_left_comm _ a,mul_sum]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have he : i+k+(n-1-i+1) = n+k := by have := mem_range.mp hi; omega
  rw [mul_mul_mul_comm,← pow_add,he]

theorem enlarged_identity {a z : ℝ} (ha : a * C z < 1) :
    (1 + a * enlargedC z a) = (1-a*C z)⁻¹ := by
  have hd := sub_pos.mpr ha
  unfold enlargedC
  field_simp
  ring

theorem augmentedFree_partial {a z : ℝ} (hz : z ∈ Ioo 0 radius)
    (ha : 0 ≤ a) (hr : a * C z < 1) (N : ℕ) :
    (∑ n ∈ range N, ENNReal.ofReal z ^ (n+1) * augmentedFree (ENNReal.ofReal a) n) ≤
      ENNReal.ofReal (enlargedC z a) := by
  have hs := free_tsum hz (le_refl 0) ⟨le_refl 0,le_refl 0⟩
  rw [tail_diag,tilt_zero] at hs
  induction N with
  | zero => simp
  | succ N ih =>
    have h := block_rec_bound
      (P := fun n => ENNReal.ofReal z ^ (n+1) * augmentedFree (ENNReal.ofReal a) n)
      (Q := fun n => ENNReal.ofReal z ^ (n+1) * minima n 0 (Ici 0))
      (R := fun n => ENNReal.ofReal z ^ (n+1) * augmentedFree (ENNReal.ofReal a) n)
      (a := ENNReal.ofReal a)
      (weighted_block_rec (augmentedFree_rec _) _ 1) N
    rw [hs] at h
    refine h.trans ((mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ih))).trans
      (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg ha (enlargedC_nonneg hz hr)),
      ← ENNReal.ofReal_mul (C_pos hz).le,enlarged_identity hr,← div_eq_mul_inv]
    rfl

theorem augmentedFree_tsum {a z : ℝ} (hz : z ∈ Ioo 0 radius)
    (ha : 0 ≤ a) (hr : a * C z < 1) :
    (∑' n, ENNReal.ofReal z ^ (n+1) * augmentedFree (ENNReal.ofReal a) n) ≤
      ENNReal.ofReal (enlargedC z a) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (augmentedFree_partial hz ha hr)

theorem augmentedFixed_tsum {a z : ℝ} (hz : z ∈ Ioo 0 radius)
    (ha : 0 ≤ a) (hr : a * C z < 1) :
    (∑' n, ENNReal.ofReal z ^ n * augmentedFixed (ENNReal.ofReal a) n) ≤
      ENNReal.ofReal (enlargedU z a) := by
  have hs := fixed_tsum hz (le_refl 0)
  rw [tilt_zero] at hs
  rw [ENNReal.tsum_eq_iSup_nat' (Filter.tendsto_add_atTop_nat 1)]
  refine iSup_le fun N => ?_
  have h := block_rec_bound
    (P := fun n => ENNReal.ofReal z ^ n * augmentedFixed (ENNReal.ofReal a) n)
    (Q := fun n => ENNReal.ofReal z ^ n * fixed n 0)
    (R := fun n => ENNReal.ofReal z ^ (n+1) * augmentedFree (ENNReal.ofReal a) n)
    (a := ENNReal.ofReal a)
    (weighted_block_rec (augmentedFixed_rec _) _ 0) N
  rw [hs] at h
  refine h.trans ((mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
    (augmentedFree_partial hz ha hr N)))).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (mul_nonneg ha (enlargedC_nonneg hz hr)),
    ← ENNReal.ofReal_mul (U_pos _).le,enlarged_identity hr,← div_eq_mul_inv]
  rfl

end NonlinearEW.Positive
