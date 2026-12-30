import NonlinearEW.PositiveZeroHeights

/-!
# Factorization at zero gaps

An inequality crossing a zero gap is the sum of the inequalities
on the two sides. The first block keeps its original boundary
condition. The second is always a nonempty free block.
-/
open MeasureTheory Set Finset Filter Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def startIndicator (n : ℕ) (x : ℝ) (p : Path) := hit 0 (best n (push (0,x) p))

def startMass (n : ℕ) (x : ℝ) := ∫⁻ p, startIndicator n x p ∂gaps n 0

def augmentedMass (a : ℝ≥0∞) (n : ℕ) (x : ℝ) :=
  ∫⁻ p, startIndicator n x p ∂withZeros a n

def augmentedFree (a : ℝ≥0∞) (n : ℕ) := ∫⁻ x, augmentedMass a n x ∂marks

def augmentedFixed (a : ℝ≥0∞) (n : ℕ) := augmentedMass a n 0

@[fun_prop] theorem measurable_startIndicator {A : Type} [MeasurableSpace A]
    (n : ℕ) {x : A → ℝ} {p : A → Path} (hx : Measurable x) (hp : Measurable p) :
    Measurable fun t => startIndicator n (x t) (p t) :=
  (measurable_hit 0).comp (by fun_prop)

@[fun_prop] theorem measurable_startMass (n : ℕ) : Measurable (startMass n) := by
  unfold startMass
  fun_prop

theorem start_mass_integral (n : ℕ) : (∫⁻ x, startMass n x ∂marks) = minima n 0 (Ici 0) :=
  (minima_tail _ _ _).symm

theorem startIndicator_split {i j : ℕ} {p q : Path}
    (hp : above i 0 p) (hq : above j 0 q) (x y : ℝ) :
    startIndicator (i+j+1) x (paste i p (push (0,y) q)) =
      startIndicator i x p * startIndicator j y q := by
  unfold startIndicator hit
  simp only [best_split hp hq,le_combine]
  by_cases hl : 0 ≤ best i (push (0,x) p)
  · by_cases hr : 0 ≤ best j (push (0,y) q)
    · simp [hl,hr,add_nonneg hl hr]
    · simp [hr]
  · simp [hl]

theorem firstZero_product (a : ℝ≥0∞) (i j : ℕ) (x : ℝ) :
    firstZero a i j (startIndicator (i+j+1) x) = startMass i x * augmentedFree a j := by
  have hm : Measurable (startIndicator i x) :=
    measurable_startIndicator _ measurable_const measurable_id
  rw [startMass,← lintegral_mul_const _ hm,firstZero]
  refine lintegral_congr_ae ?_
  filter_upwards [gaps_ae i 0] with p hp
  have he (y : ℝ) :
      (∫⁻ q, startIndicator (i+j+1) x (paste i p (push (0,y) q)) ∂withZeros a j) =
        startIndicator i x p * augmentedMass a j y := by
    rw [augmentedMass,← lintegral_const_mul _ (by
      exact measurable_startIndicator _ measurable_const measurable_id)]
    refine lintegral_congr_ae ?_
    filter_upwards [withZeros_ae a j] with q hq
    exact startIndicator_split hp hq x y
  simp_rw [he]
  rw [lintegral_const_mul _ (by unfold augmentedMass; fun_prop)]
  rfl

theorem augmentedMass_rec (a : ℝ≥0∞) (n : ℕ) (x : ℝ) :
    augmentedMass a n x = startMass n x +
      a * ∑ i ∈ range n, startMass i x * augmentedFree a (n-1-i) := by
  have hm : Measurable (startIndicator n x) := measurable_startIndicator _ measurable_const measurable_id
  rw [augmentedMass,withZeros_split a n hm,startMass]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have h : i + (n-1-i) + 1 = n := by have := mem_range.mp hi; omega
  simpa only [h] using firstZero_product a i (n-1-i) x

theorem augmentedFree_rec (a : ℝ≥0∞) (n : ℕ) :
    augmentedFree a n = minima n 0 (Ici 0) +
      a * ∑ i ∈ range n, minima i 0 (Ici 0) * augmentedFree a (n-1-i) := by
  have hm (i : ℕ) : Measurable fun x => startMass i x * augmentedFree a (n-1-i) :=
    (measurable_startMass i).mul measurable_const
  conv_lhs => rw [augmentedFree]
  simp_rw [augmentedMass_rec]
  rw [lintegral_add_left (measurable_startMass _),start_mass_integral,
    lintegral_const_mul _ (by exact Finset.measurable_fun_sum _ fun i _ => hm i),
    lintegral_finsetSum _ (fun i _ => hm i)]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_mul_const _ (measurable_startMass i),start_mass_integral]

theorem augmentedFixed_rec (a : ℝ≥0∞) (n : ℕ) :
    augmentedFixed a n = fixed n 0 +
      a * ∑ i ∈ range n, fixed i 0 * augmentedFree a (n-1-i) :=
  augmentedMass_rec a n 0

@[simp] theorem augmentedFixed_zero (a : ℝ≥0∞) : augmentedFixed a 0 = 1 := by
  simp [augmentedFixed_rec]

@[simp] theorem augmentedFree_zero (a : ℝ≥0∞) : augmentedFree a 0 = 1 := by
  rw [augmentedFree_rec]
  simp [minima_zero _ (le_refl 0)]

end NonlinearEW.Positive
