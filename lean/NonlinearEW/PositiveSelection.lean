import NonlinearEW.PositiveSizes

/-!
# Selection of visits

The time row is in decreasing order. Selecting a subset leaves a
decreasing row, and the denominator of the traversal is exactly the
product of the consecutive gaps of that row, including both end gaps.
-/
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def subrow {X : Type} [Zero X] : ℕ → (ℕ → X) → Bits → (ℕ → X)
  | 0, _, _ => 0
  | n+1, u, s => if s 0 then push (u 0) (subrow n (rest u) (rest s))
      else subrow n (rest u) (rest s)

def selected (n : ℕ) (s : Bits) := (range n).filter (fun i => s i)

theorem selected_bits {n : ℕ} {J : Finset ℕ} (hJ : J ⊆ range n) : selected n (bits J) = J := by
  ext i
  simp only [selected,mem_filter,bits_true,and_iff_right_iff_imp]
  exact fun h => hJ h

theorem card_selected_succ (n : ℕ) (s : Bits) :
    (selected (n+1) s).card = (selected n (rest s)).card + (if s 0 then 1 else 0) := by
  rw [selected,selected,card_filter,card_filter,sum_range_succ']
  rfl

theorem prod_selected_succ {X : Type} [CommMonoid X] (n : ℕ) (s : Bits) (v : ℕ → X) :
    (∏ i ∈ selected (n+1) s, v i) =
      (∏ i ∈ selected n (rest s), rest v i) * (if s 0 then v 0 else 1) := by
  rw [selected,selected,prod_filter,prod_filter,prod_range_succ']
  rfl

theorem descending_mono {n : ℕ} {u : Row} {t T : ℝ} (hu : descending n t u) (ht : t ≤ T) :
    descending n T u := by
  cases n with
  | zero => trivial
  | succ n => exact ⟨⟨hu.1.1,hu.1.2.trans_le ht⟩,hu.2⟩

theorem descending_subrow {n : ℕ} {u : Row} {t : ℝ} (hu : descending n t u) (s : Bits) :
    descending (selected n s).card t (subrow n u s) := by
  induction n generalizing t u s with
  | zero => simp [selected,descending]
  | succ n ih =>
    rw [card_selected_succ,subrow]
    split
    · rw [descending,push_zero,rest_push]
      exact ⟨hu.1,ih hu.2 _⟩
    · exact descending_mono (ih hu.2 _) hu.1.2.le

theorem descending_selection {n : ℕ} {u : Row} {t : ℝ} (hu : descending n t u)
    {J : Finset ℕ} (hJ : J ⊆ range n) : descending J.card t (subrow n u (bits J)) := by
  simpa only [selected_bits hJ] using descending_subrow hu (bits J)

theorem addFirst_lengths (n : ℕ) (t : ℝ) (u : Row) :
    addFirst (lengths (n+1) t u) = lengths n t (rest u) := by
  cases n with
  | zero => simp [addFirst,lengths,push]
  | succ n =>
    rw [lengths,lengths,lengths,addFirst,rest_push,rest_push,push_zero]
    change push (t-u 0 + (u 0-rest u 0)) _ = _
    rw [sub_add_sub_cancel]

theorem traversal_selection (n : ℕ) (t : ℝ) (u v : Row) (s : Bits) :
    traversal n (lengths n t u) v s =
      (∏ i ∈ selected n s, v i) /
        overhead (selected n s).card (lengths (selected n s).card t (subrow n u s)) := by
  induction n generalizing t u v s with
  | zero => simp [traversal,selected,lengths]
  | succ n ih =>
    rw [card_selected_succ,prod_selected_succ,subrow,traversal]
    split
    · rw [lengths,lengths,push_zero,push_zero,rest_push,rest_push,overhead_succ,ih]
      simp only [push_zero,rest_push,div_eq_mul_inv,mul_inv_rev]
      ring
    · rw [addFirst_lengths,ih,mul_one,Nat.add_zero]

theorem traversal_ratio (n : ℕ) (t : ℝ) (u v : Row) {J : Finset ℕ} (hJ : J ⊆ range n) :
    traversal n (lengths n t u) v (bits J) =
      (∏ i ∈ J, v i) /
        (∏ i ∈ range (J.card+1), lengths J.card t (subrow n u (bits J)) i) := by
  rw [traversal_selection,selected_bits hJ,overhead]

@[fun_prop] theorem measurable_subrow {X A : Type} [MeasurableSpace X] [Zero X] [MeasurableSpace A]
    (n : ℕ) (s : Bits) {u : A → ℕ → X} (hu : Measurable u) :
    Measurable fun a => subrow n (u a) s := by
  induction n generalizing s u with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases h : s 0
    · simp only [subrow,ite_eq_left h]
      exact measurable_row_push ((measurable_pi_apply 0).comp hu)
        (ih _ (measurable_row_rest.comp hu))
    · simp only [subrow,ite_eq_right h]
      exact ih _ (measurable_row_rest.comp hu)

end NonlinearEW.Positive
