import NonlinearEW.PositiveBlock

/-!
# Equal time intervals and independent blocks
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal


def markTime (t : ℝ) (J i : ℕ) := i * (t / J)

@[simp] theorem mark_zero (t : ℝ) (J : ℕ) : markTime t J 0 = 0 := by simp [markTime]

@[simp] theorem mark_top (t : ℝ) (J : ℕ) [NeZero J] : markTime t J J = t := by
  unfold markTime
  have : (J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

theorem mark_mono (ht : 0 ≤ t) (J : ℕ) : Monotone (markTime t J) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem mark_nonneg (ht : 0 ≤ t) (J i : ℕ) : 0 ≤ markTime t J i := by
  unfold markTime
  positivity

def leftTime (t : ℝ) {J : ℕ} (j : Fin J) := markTime t J j.val
def rightTime (t : ℝ) {J : ℕ} (j : Fin J) := markTime t J (j.val+1)

theorem time_width (t : ℝ) {J : ℕ} (j : Fin J) : rightTime t j - leftTime t j = t / J := by
  simp only [leftTime,rightTime,markTime,Nat.cast_add,Nat.cast_one]
  ring

theorem segment (ht : 0 ≤ t) {J : ℕ} [NeZero J] (j : Fin J) :
    Slab t (leftTime t j) (rightTime t j) := by
  refine ⟨mark_nonneg ht _ _,mark_mono ht J (Nat.le_succ _),?_⟩
  simpa only [mark_top,rightTime] using mark_mono ht J (show j.val+1 ≤ J from j.isLt)

theorem segments_disjoint (ht : 0 ≤ t) (J : ℕ) :
    Pairwise fun i j : Fin J =>
      Disjoint (Set.Ioo (leftTime t i) (rightTime t i))
        (Set.Ioo (leftTime t j) (rightTime t j)) := by
  intro i j h
  refine Set.disjoint_left.mpr fun _ hi hj => ?_
  rcases lt_or_gt_of_ne h with h|h
  · exact (not_lt.mpr (mark_mono ht J (show i.val+1 ≤ j.val from h))) (hj.1.trans hi.2)
  · exact (not_lt.mpr (mark_mono ht J (show j.val+1 ≤ i.val from h))) (hi.1.trans hj.2)

theorem Control.area_sum (g : Control t B H U) (ht : 0 ≤ t) (J : ℕ) [NeZero J] :
    ∑ j : Fin J, area B (leftTime t j) (rightTime t j) = area B 0 t := by
  let f (i : ℕ) := area B 0 (markTime t J i)
  have h (j : Fin J) : area B (leftTime t j) (rightTime t j) = f (j.val+1)-f j.val := by
    have a := segment ht j
    have he := g.area_split (show Slab t 0 (rightTime t j) from
      ⟨le_rfl,a.left.trans a.order,a.right⟩) a.left a.order
    exact eq_sub_of_add_eq' he.symm
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),sum_range_sub]
  simp [f,area]

def coefficient (m : ℕ) (κ M τ b : ℝ) := totalMass m κ M τ b / (κ*τ)

theorem Setup.coeff_nn (h : Setup α β κ L b) (m : ℕ) :
    0 ≤ coefficient m κ (β*L) (2-α) b :=
  div_nonneg (h.totalMass_nn m) (mul_nonneg h.strength h.tau.le)

/-- A normalized strict approximation localized to one cell of the grid. -/
def part (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (j : Fin J) (ω : Ω) :=
  (√(κ*(2-α)))⁻¹ * block hN h g (segment ht j) le_rfl m ω

theorem part_centered (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (j : Fin J) :
    Centered P (part hN h g ht m j) :=
  (block_centered hN h g (segment ht j) le_rfl m).scale _

theorem parts_independent (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    iIndepFun (part hN h g ht m (J := J)) P := by
  let A (j : Fin J) : Set (Atom Plane) := Prod.fst ⁻¹' Set.Ioo (leftTime t j) (rightTime t j)
  refine Ordered.determined_independent (U := A) hN (fun _ =>
    measurable_fst measurableSet_Ioo) ?_ fun j => (Ordered.Determined.const _).mul
      (block_local hN h g (segment ht j) le_rfl m)
  exact fun _ _ h => Set.disjoint_left.mpr fun _ ha hb =>
    Set.disjoint_left.mp (segments_disjoint ht J h) ha hb

theorem part_v (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (j : Fin J) :
    (area B (leftTime t j) (rightTime t j) - U * (m*fromLog (2-α) 1 b)) *
        coefficient m κ (β*L) (2-α) b ≤
      Normal.v P (part hN h g ht m j) ∧
    Normal.v P (part hN h g ht m j) ≤ area B (leftTime t j) (rightTime t j) *
      coefficient m κ (β*L) (2-α) b := by
  have hp := mul_nonneg h.strength h.tau.le
  have he := block_variance_bounds hN h g (segment ht j) le_rfl m
  unfold part
  rw [v_scale,inv_pow,Real.sq_sqrt hp,inv_mul_eq_div,coefficient,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right he.1 hp,div_le_div_of_nonneg_right he.2 hp⟩

theorem part_q (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control t B H U) (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (j : Fin J) :
    q P (part hN h g ht m j) ≤ Normal.v P (part hN h g ht m j) *
      (1920^m * (U * (t / J) * coefficient m κ (β*L) (2-α) b +
        fixedUpper κ (β*L) (2-α) b H m / (κ*(2-α)))) := by
  have hv : Normal.v P (part hN h g ht m j) ≤
      U * (t / J) * coefficient m κ (β*L) (2-α) b := by
    refine (part_v hN h g ht m j).2.trans (mul_le_mul_of_nonneg_right ?_ (h.coeff_nn _))
    simpa only [time_width] using g.area_le (segment ht j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hv _) (by positivity)) (v_nn ..))
  unfold part
  rw [q_scale,v_scale,show (4:ℕ) = 2*2 from rfl,pow_mul,inv_pow,
    Real.sq_sqrt (mul_nonneg h.strength h.tau.le)]
  refine (mul_le_mul_of_nonneg_left (block_fourth hN h g (segment ht j) le_rfl m)
    (sq_nonneg _)).trans_eq ?_
  ring

end NonlinearEW.Positive
