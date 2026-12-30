import NonlinearEW.PositiveProfiles
import NonlinearEW.PositiveBarrier

/-!
# From individual orders to finite series

A square of allowed left and right orders contains the triangle cut off
by their total order. Conversely the square fits in a larger triangle.
This gives both inequalities required for the comparison argument.
-/
open MeasureTheory Set Filter Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

private def triangle (n : ℕ) := ((range (n+1)) ×ˢ (range (n+1))).filter
  (fun p : ℕ × ℕ => p.1 + p.2 ≤ n)

private theorem mem_triangle (n i j : ℕ) : (i,j) ∈ triangle n ↔ i+j ≤ n := by
  simp only [triangle, mem_filter, mem_product, Finset.mem_range]
  omega

private theorem sum_triangle (n : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ p ∈ triangle n, f p.1 p.2 := by
  rw [sum_sigma' (σ := fun _ => ℕ)]
  refine sum_bij' (fun p _ => (p.2,p.1-p.2))
    (fun p _ => ⟨p.1+p.2,p.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma, Finset.mem_range] at h
    rw [mem_triangle]
    dsimp
    omega
  · rintro ⟨i,j⟩ h
    rw [mem_triangle] at h
    simp only [mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨k,i⟩ h
    simp only [mem_sigma, Finset.mem_range] at h
    simpa using (show i+(k-i) = k by omega)
  · rintro ⟨i,j⟩ _
    simp

theorem triangle_le_square (n : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑ k ∈ range (n+1), ∑ i ∈ range (k+1), f i (k-i)) ≤
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), f i j := by
  rw [sum_triangle, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => bot_le)

theorem rectangle_le_triangle (n m : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (m+1), f i j) ≤
      ∑ k ∈ range (n+m+1), ∑ i ∈ range (k+1), f i (k-i) := by
  rw [sum_triangle, ← sum_product']
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bot_le)
  rintro ⟨i,j⟩ h
  simp only [mem_product, Finset.mem_range] at h
  rw [mem_triangle]
  omega

def freePartial (z : ℝ) (n : ℕ) (t : ℝ) : Measure ℝ :=
  ∑ i ∈ range (n+1), (ENNReal.ofReal z) ^ (i+1) • minima i t

def fixedPartial (z : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range (n+1), (ENNReal.ofReal z) ^ i * fixed i t

instance (z : ℝ) (n : ℕ) (t : ℝ) : SFinite (freePartial z n t) := by
  induction n with
  | zero => simp [freePartial]; infer_instance
  | succ n ih =>
    rw [freePartial, sum_range_succ]
    unfold freePartial at ih
    infer_instance

theorem freePartial_apply (z : ℝ) (n : ℕ) (t : ℝ) (s : Set ℝ) :
    freePartial z n t s =
      ∑ i ∈ range (n+1), (ENNReal.ofReal z) ^ (i+1) * minima i t s := by
  rw [freePartial, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]

theorem freePartial_zero {z : ℝ} (hz : 0 ≤ z) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    freePartial z 0 t (Ici u) = ENNReal.ofReal (z * Real.exp (-u)) := by
  simp [freePartial_apply, minima_zero t hu, ENNReal.ofReal_mul hz]

@[simp] theorem fixedPartial_zero (z t : ℝ) : fixedPartial z 0 t = 1 := by
  simp [fixedPartial]

theorem cross_partial_left (z b u : ℝ) (n : ℕ) (m : Measure ℝ) :
    cross b u (freePartial z n b) m =
      ∑ i ∈ range (n+1), ENNReal.ofReal z ^ (i+1) * cross b u (minima i b) m := by
  simp only [freePartial, cross, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]

theorem cross_partial (z b u : ℝ) (n m : ℕ) :
    cross b u (freePartial z n b) (freePartial z m b) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
        ENNReal.ofReal z ^ (i+1+j+1) * cross b u (minima i b) (minima j b) := by
  rw [cross_partial_left]
  refine sum_congr rfl fun i _ => ?_
  rw [cross_comm, cross_partial_left, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cross_comm b u (minima j b), ← mul_assoc, ← pow_add,
    show i+1+(j+1) = i+1+j+1 by omega]

def freeJoin (z t u : ℝ) (i j : ℕ) :=
  ENNReal.ofReal z ^ (i+1+j+1) *
    ∫⁻ b in Ici t, cross b u (minima i b) (minima j b)

def fixedJoin (z t : ℝ) (i j : ℕ) :=
  ENNReal.ofReal z ^ (i+j+1) *
    ∫⁻ b in Ici t, fixed i b * minima j b (Ici b)

theorem freeStep_eq (z t u : ℝ) (n : ℕ) :
    freeStep z (freePartial z n) t u = ENNReal.ofReal (z * Real.exp (-u)) +
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), freeJoin z t u i j := by
  have hm (i j : ℕ) : Measurable (fun b => ENNReal.ofReal z ^ (i+1+j+1) *
      cross b u (minima i b) (minima j b)) :=
    measurable_const.mul (measurable_cross_minima i j u)
  unfold freeStep
  simp_rw [cross_partial]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [lintegral_finsetSum _ (fun j _ => hm i j)]
  exact sum_congr rfl fun j _ => lintegral_const_mul _ (measurable_cross_minima i j u)

theorem freePartial_succ {z : ℝ} (hz : 0 ≤ z) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    freePartial z (n+1) t (Ici u) = ENNReal.ofReal (z * Real.exp (-u)) +
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), freeJoin z t u i (k-i) := by
  rw [freePartial_apply, sum_range_succ', add_comm, pow_one, minima_zero _ hu,
    ENNReal.ofReal_mul hz]
  refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
  rw [free_recursion, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [freeJoin, show i+1+(k-i)+1 = k+1+1 by have := Finset.mem_range.mp hi; omega]

theorem fixedStep_eq (z t : ℝ) (n m : ℕ) :
    fixedStep (fixedPartial z n) (freePartial z m) t =
      1 + ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), fixedJoin z t i j := by
  have he (b : ℝ) : fixedPartial z n b * freePartial z m b (Ici b) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), ENNReal.ofReal z ^ (i+j+1) *
        (fixed i b * minima j b (Ici b)) := by
    rw [fixedPartial, freePartial_apply, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← pow_add, show i+(j+1) = i+j+1 by omega]
  have hm (i j : ℕ) : Measurable (fun b => ENNReal.ofReal z ^ (i+j+1) *
      (fixed i b * minima j b (Ici b))) :=
    measurable_const.mul ((measurable_fixed i).mul (measurable_diag j))
  unfold fixedStep
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hm i j))]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [lintegral_finsetSum _ (fun j _ => hm i j)]
  exact sum_congr rfl fun j _ => lintegral_const_mul _
    ((measurable_fixed i).mul (measurable_diag j))

theorem fixedPartial_succ (z : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    fixedPartial z (n+1) t = 1 +
      ∑ k ∈ range (n+1), ∑ i ∈ range (k+1), fixedJoin z t i (k-i) := by
  rw [fixedPartial, sum_range_succ', add_comm, fixed_zero, pow_zero, one_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun k _ => ?_)
  rw [fixed_recursion _ ht, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [fixedJoin, show i+(k-i)+1 = k+1 by have := Finset.mem_range.mp hi; omega]

end NonlinearEW.Positive
