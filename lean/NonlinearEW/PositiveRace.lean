import NonlinearEW.PositiveMemoryless

/-!
# The minimum of independent exponential clocks

For a fixed winner the residual clocks have their original joint law.
For upper bounds the argument does not require a separate proof that ties
have measure zero.
-/
open MeasureTheory Function Finset Real Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def wins (n j : ℕ) (δ E : Row) :=
  exceeds n (eraseRow j δ) (E j / δ j) (eraseRow j E)

def remainderRow (n j : ℕ) (δ E : Row) :=
  residual n (eraseRow j δ) (E j / δ j) (eraseRow j E)

theorem measurable_wins (n j : ℕ) (δ : Row) : MeasurableSet {E | wins n j δ E} :=
  measurable_exceeds _ _ (by fun_prop) (by fun_prop)

@[fun_prop] theorem measurable_remainderRow (n j : ℕ) (δ : Row) :
    Measurable (remainderRow n j δ) := by
  unfold remainderRow
  fun_prop

theorem wins_iff {n j : ℕ} (hj : j ≤ n) {δ E : Row} (hd : ∀ i ≤ n, 0 < δ i) :
    wins n j δ E ↔ ∀ i ≤ n, E j / δ j ≤ E i / δ i := by
  constructor
  · intro h i hi
    rcases lt_trichotomy i j with h'|h'|h'
    · apply (le_div_iff₀ (hd i hi)).mpr
      simpa only [eraseRow_apply,ite_eq_left h'] using h i (h'.trans_le hj)
    · exact h' ▸ le_rfl
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      apply (le_div_iff₀ (hd _ hi)).mpr
      simpa only [eraseRow_apply,ite_eq_right (show ¬ i < j by omega)] using h i (by omega)
  · intro h i hi
    rw [eraseRow_apply,eraseRow_apply]
    split
    · exact (le_div_iff₀ (hd i (by omega))).mp (h i (by omega))
    · exact (le_div_iff₀ (hd (i+1) (by omega))).mp (h (i+1) (by omega))

theorem winner_integral {n j : ℕ} (hj : j ≤ n) {δ : Row} (hd : ∀ i ≤ n, 0 < δ i)
    {G : Row → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ E in {E | wins n j δ E}, G (remainderRow n j δ E) ∂rowLaw marks (n+1)) =
      ENNReal.ofReal (δ j / span n δ) * ∫⁻ E, G E ∂rowLaw marks n := by
  have hs : 0 < span n δ := sum_pos (fun i hi => hd i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hj' := hd j hj
  have hd' (i : ℕ) (hi : i < n) : 0 < eraseRow j δ i := by
    rw [eraseRow_apply]
    split <;> exact hd _ (by omega)
  have hm := measurable_wins n j δ
  rw [← lintegral_indicator hm, row_insert hj (by apply Measurable.indicator _ hm; fun_prop),
    ← marks_laplace hj' hs,← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [marks_ae] with z hz
  have he : MeasurableSet {p | exceeds n (eraseRow j δ) (z / δ j) p} :=
    measurable_exceeds _ _ measurable_const measurable_id
  rw [← sum_eraseRow hj,← row_residual hd' (div_pos hz hj').le hG,← lintegral_indicator he]
  refine lintegral_congr fun p => ?_
  by_cases hp : exceeds n (eraseRow j δ) (z / δ j) p <;>
    simp [Set.indicator,wins,remainderRow,hp]

theorem race_bound {n : ℕ} {δ : Row} (hd : ∀ i ≤ n, 0 < δ i)
    {D : Row → ℝ≥0∞} {G : ℕ → Row → ℝ≥0∞} (hG : ∀ j, Measurable (G j))
    (h : ∀ j ≤ n, ∀ E, (∀ i ≤ n, 0 < E i) → wins n j δ E →
      D E ≤ G j (remainderRow n j δ E)) :
    (∫⁻ E, D E ∂rowLaw marks (n+1)) ≤
      ∑ j ∈ range (n+1), ENNReal.ofReal (δ j / span n δ) * ∫⁻ E, G j E ∂rowLaw marks n := by
  let f (j : ℕ) := {E | wins n j δ E}.indicator (fun E => G j (remainderRow n j δ E))
  have hm (j : ℕ) : Measurable (f j) :=
    ((hG j).comp (measurable_remainderRow _ _ _)).indicator (measurable_wins _ _ _)
  calc
    _ ≤ ∫⁻ E, ∑ j ∈ range (n+1), f j E ∂rowLaw marks (n+1) := by
      refine lintegral_mono_ae ?_
      filter_upwards [row_ae (n+1) marks_ae] with E hE
      obtain ⟨j,hj,hmin⟩ := exists_min_image (range (n+1)) (fun i => E i / δ i)
        (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have hw : wins n j δ E := (wins_iff hj' hd).mpr
        (fun i hi => hmin i (mem_range.mpr (Nat.lt_succ_of_le hi)))
      refine le_trans ?_ (single_le_sum (f := fun i => f i E) (fun _ _ => bot_le) hj)
      rw [show f j E = G j (remainderRow n j δ E) from Set.indicator_of_mem hw _]
      exact h j hj' E (fun i hi => hE i (Nat.lt_succ_of_le hi)) hw
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => hm i)]
      refine sum_congr rfl fun j hj => ?_
      unfold f
      rw [lintegral_indicator (measurable_wins _ _ _)]
      exact winner_integral (Nat.le_of_lt_succ (mem_range.mp hj)) hd (hG j)

end NonlinearEW.Positive
