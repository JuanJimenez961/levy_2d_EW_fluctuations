import NonlinearEW.PositiveMobius
import NonlinearEW.PositiveSeries

/-!
# Free, one-endpoint, and two-endpoint restrictions on an ordered path

For `n` jumps, the extra entry at position `n` in the bridge case carries
the terminal gap. The terminal vertex weight cancels in the normalization.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive

inductive Ends where
  | free
  | point
  | bridge
  deriving DecidableEq

def bits (J : Finset ℕ) : Bits := fun i => decide (i ∈ J)
@[simp] theorem bits_true (J : Finset ℕ) (i : ℕ) : bits J i = true ↔ i ∈ J := by simp [bits]
@[simp] theorem bits_empty : bits ∅ = nonePicked := by funext i; simp [bits, nonePicked]

theorem bits_union (I J : Finset ℕ) : bits (I ∪ J) = either (bits I) (bits J) := by
  funext i
  simp [bits, either]

theorem bits_inter (I J : Finset ℕ) : bits (I ∩ J) = both (bits I) (bits J) := by
  funext i
  simp [bits, both]

theorem prefix_congr (n : ℕ) {s v : Bits} (h : ∀ i < n, s i = v i) (p : Path) :
    picked n s = picked n v ∧ incoming n p s = incoming n p v ∧ cost n p s = cost n p v := by
  induction n generalizing s v p with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hp,hi,hc⟩ := ih (s := rest s) (v := rest v)
      (fun i h' => h (i+1) (Nat.succ_lt_succ h')) (rest p)
    simp only [picked, incoming, cost, h 0 (Nat.succ_pos _), hp, hi, hc, and_self]

theorem prefix_subset (n : ℕ) (s : Bits) :
    ∃ J ⊆ range n, ∀ i < n, bits J i = s i := by
  refine ⟨(range n).filter (fun i => s i), filter_subset _ _, fun i hi => ?_⟩
  simp [bits, hi]

theorem bits_range_succ (n : ℕ) : bits (range (n+1)) = push true (bits (range n)) := by
  funext i
  cases i <;> simp [bits, push]

theorem bits_single_succ (n : ℕ) : bits {n+1} = push false (bits {n}) := by
  funext i
  cases i <;> simp [bits, push]

theorem bits_range_last (n : ℕ) : insert n (range n) = range (n+1) := by
  ext i
  simp
  omega

theorem terminal_picked (n : ℕ) : picked (n+1) (bits {n}) = true := by
  induction n with
  | zero => simp [picked]
  | succ n ih => rw [bits_single_succ, picked, rest_push, push_zero, ih, Bool.false_or]

theorem terminal_cost (n : ℕ) (p : Path) : cost (n+1) p (bits {n}) = (p n).2 := by
  induction n generalizing p with
  | zero => simp [cost, incoming]
  | succ n ih =>
    rw [bits_single_succ, cost, rest_push, push_zero, ih]
    simp [rest]

/-- Smallest of all `n+1` incoming heights. -/
def leastGap (n : ℕ) (p : Path) := incoming (n+1) p (bits {n})

@[simp] theorem leastGap_zero (p : Path) : leastGap 0 p = (p 0).1 := by
  simp [leastGap, incoming]

theorem leastGap_succ (n : ℕ) (p : Path) :
    leastGap (n+1) p = min (p 0).1 (leastGap n (rest p)) := by
  rw [leastGap, bits_single_succ, incoming, rest_push, push_zero, ite_eq_left (terminal_picked _)]
  rfl

theorem leastGap_le (n : ℕ) (p : Path) : ∀ i ≤ n, leastGap n p ≤ (p i).1 := by
  induction n generalizing p with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi, leastGap_zero]
  | succ n ih =>
    intro i hi
    rw [leastGap_succ]
    cases i with
    | zero => exact min_le_left _ _
    | succ i => exact min_le_of_right_le (ih (rest p) i (Nat.le_of_succ_le_succ hi))

theorem leastGap_attained (n : ℕ) (p : Path) :
    ∃ i ≤ n, leastGap n p = (p i).1 := by
  induction n generalizing p with
  | zero => exact ⟨0,le_rfl,leastGap_zero p⟩
  | succ n ih =>
    rw [leastGap_succ]
    obtain ⟨i, hi, he⟩ := ih (rest p)
    rcases le_total (p 0).1 (leastGap n (rest p)) with h | h
    · exact ⟨0,Nat.zero_le _,min_eq_left h⟩
    · exact ⟨i+1,Nat.succ_le_succ hi,(min_eq_right h).trans he⟩

def pinned (n : ℕ) (p : Path) (s : Bits) := cost n p s - incoming n p s

def score (e : Ends) (n : ℕ) (p : Path) (J : Finset ℕ) : ℝ :=
  match e with
  | .free => cost n p (bits J)
  | .point => pinned n p (bits J)
  | .bridge => pinned (n+1) p (bits (insert n J)) - pinned (n+1) p (bits {n})

@[simp] theorem score_empty (e : Ends) (n : ℕ) (p : Path) : score e n p ∅ = 0 := by
  cases e <;> simp [score, pinned, incoming_empty p (picked_none n)]

theorem pinned_submodular {n : ℕ} {p : Path} (hp : above n 0 p) (s v : Bits) :
    pinned n p (either s v) + pinned n p (both s v) ≤ pinned n p s + pinned n p v := by
  simpa only [boundary_full, pinned] using boundary_submodular hp s v (le_max_left 0 (p 0).1)

theorem above_prefix {n m : ℕ} {b : ℝ} {p : Path} (h : above n b p) (hm : m ≤ n) :
    above m b p := by
  induction m generalizing n p with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [above] at h ⊢
      exact ⟨h.1, ih h.2 (by omega)⟩

theorem above_iff {n : ℕ} {b : ℝ} {p : Path} : above n b p ↔ ∀ i < n, b ≤ (p i).1 := by
  induction n generalizing p with
  | zero => simp [above]
  | succ n ih =>
    rw [above, ih]
    constructor
    · rintro ⟨h,h'⟩ (_|i) hi
      · exact h
      · exact h' i (Nat.lt_of_succ_lt_succ hi)
    · exact fun h => ⟨h 0 (Nat.succ_pos _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

theorem score_submodular {n : ℕ} {p : Path} (hp : above (n+1) 0 p) (e : Ends) :
    Submod (score e n p) := by
  intro I J
  have h := above_prefix hp (Nat.le_succ n)
  cases e with
  | free =>
    simp only [score,bits_union,bits_inter]
    exact cost_submodular h _ _
  | point =>
    simp only [score,bits_union,bits_inter]
    exact pinned_submodular h _ _
  | bridge =>
    simp only [score, insert_union_distrib n I J, insert_inter_distrib I J n, bits_union, bits_inter]
    linarith [pinned_submodular hp (bits (insert n I)) (bits (insert n J))]

theorem score_minbad {n : ℕ} {p : Path} (hp : above (n+1) 0 p) (e : Ends)
    (hn : 0 < n) (hd : defect (score e n p) (range n) ≠ 0) :
    score e n p (range n) < 0 ∧ ∀ J ⊆ range n, score e n p (range n) ≤ score e n p J :=
  minbad (score_submodular hp e) (score_empty _ _ _) ⟨0, mem_range.mpr hn⟩ hd

theorem score_valid_free (n : ℕ) (p : Path) :
    valid (score .free (n+1) p) (range (n+1)) ↔ admissible n p := by
  constructor
  · intro h s _
    obtain ⟨J, hJ, e⟩ := prefix_subset (n+1) s
    rw [← (prefix_congr _ e p).2.2]
    exact h J hJ
  · intro h J _
    cases hs : picked (n+1) (bits J)
    · rw [score, cost_empty p hs]
    · exact h _ hs

theorem score_valid_point {n : ℕ} {p : Path} (hp : above n 0 p) :
    valid (score .point n p) (range n) ↔ admissible n (push (0,0) p) := by
  rw [admissible_iff, fixed_iff _ _ hp]
  constructor
  · intro h s
    obtain ⟨J, hJ, e⟩ := prefix_subset n s
    obtain ⟨_,hi,hc⟩ := prefix_congr _ e p
    rw [← hc, ← hi]
    exact h J hJ
  · exact fun h J _ => h (bits J)

theorem pinned_full (n : ℕ) (p : Path) :
    pinned n p (bits (range n)) = ∑ i ∈ range n, ((p i).2 - (p i).1) := by
  induction n generalizing p with
  | zero => simp [pinned, cost, incoming]
  | succ n ih =>
    rw [pinned, bits_range_succ, cost, incoming, push_zero, rest_push,
      ite_eq_left rfl, ite_eq_left rfl, sum_range_succ']
    have h := ih (rest p)
    unfold pinned rest at h
    unfold rest
    linarith

theorem score_full (e : Ends) (n : ℕ) (p : Path) :
    score e n p (range n) = (∑ i ∈ range n, ((p i).2 - (p i).1)) +
      match e with
      | .free => incoming n p (bits (range n))
      | .point => 0
      | .bridge => leastGap n p - (p n).1 := by
  cases e with
  | free =>
    rw [score, ← pinned_full, pinned]
    simp
  | point => simp [score, pinned_full]
  | bridge =>
    rw [score, bits_range_last, pinned_full, sum_range_succ, pinned, terminal_cost]
    unfold leastGap
    ring

theorem continuous_score (e : Ends) (n : ℕ) (J : Finset ℕ) : Continuous (fun p => score e n p J) := by
  have hm (m : ℕ) (s : Bits) : Continuous (fun p => pinned m p s) :=
    (continuous_cost _ _).sub (continuous_incoming _ _)
  cases e with
  | free => exact continuous_cost _ _
  | point => exact hm _ _
  | bridge => exact (hm _ _).sub (hm _ _)

end NonlinearEW.Positive
