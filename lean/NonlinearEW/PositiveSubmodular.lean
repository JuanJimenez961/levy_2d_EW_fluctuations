import NonlinearEW.PositiveMinimum

/-!
# Submodularity of subset costs

The proof uses a capped incoming gap as a boundary condition. Its benefit
is increasing as more vertices become available. Induction then handles
both choices at the first vertex.
-/
open Set
noncomputable section
namespace NonlinearEW.Positive

def either (s v : Bits) : Bits := fun i => s i || v i

def both (s v : Bits) : Bits := fun i => s i && v i

theorem either_comm (s v : Bits) : either s v = either v s := by
  funext i
  simp [either, Bool.or_comm]

theorem both_comm (s v : Bits) : both s v = both v s := by
  funext i
  simp [both, Bool.and_comm]

theorem picked_mono (n : ℕ) {s v : Bits} (h : ∀ i, s i = true → v i = true)
    (hs : picked n s = true) : picked n v = true := by
  induction n generalizing s v with
  | zero => simp [picked] at hs
  | succ n ih =>
    simp only [picked, Bool.or_eq_true] at hs ⊢
    exact hs.imp (h 0) (ih (s := rest s) (v := rest v) (fun i => h (i+1)))

theorem incoming_nonneg {n : ℕ} {p : Path} (hp : above n 0 p) (s : Bits) :
    0 ≤ incoming n p s := by
  cases h : picked n s with
  | false => exact (incoming_empty p h).ge
  | true => exact incoming_ge hp h

theorem incoming_le (n : ℕ) (p : Path) (s : Bits) :
    incoming n p s ≤ max 0 (p 0).1 := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n =>
    rw [incoming]
    split
    · exact le_max_right _ _
    · split
      · exact (min_le_left _ _).trans (le_max_right _ _)
      · exact le_max_left _ _

theorem incoming_mono {n : ℕ} {p : Path} (hp : above n 0 p) {s v : Bits}
    (h : ∀ i, s i = true → v i = true) : incoming n p s ≤ incoming n p v := by
  induction n generalizing s v p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [above] at hp
    have ht : ∀ i, rest s i = true → rest v i = true := fun i => h (i+1)
    cases hv : v 0 with
    | true =>
      conv_rhs => rw [incoming, ite_eq_left hv]
      simpa [max_eq_right hp.1] using incoming_le (n+1) p s
    | false =>
      have hs : s 0 = false := by
        cases h' : s 0
        · rfl
        · exact Bool.noConfusion (hv.symm.trans (h 0 h'))
      cases hsel : picked n (rest s) with
      | false => simpa [incoming, hs, hsel] using incoming_nonneg (n := n+1) hp v
      | true =>
        have hv' := picked_mono n ht hsel
        simpa [incoming, hs, hv, hsel, hv'] using
          min_le_min_left (p 0).1 (ih hp.2 ht)

/-- The incoming cost correction at cap `a`. A zero cap is the free rule. -/
def boundary (n : ℕ) (p : Path) (s : Bits) (a : ℝ) :=
  cost n p s - min a (incoming n p s)

theorem boundary_free {n : ℕ} {p : Path} (hp : above n 0 p) (s : Bits) :
    boundary n p s 0 = cost n p s := by
  rw [boundary, min_eq_left (incoming_nonneg hp s), sub_zero]

theorem boundary_full (n : ℕ) (p : Path) (s : Bits) :
    boundary n p s (max 0 (p 0).1) = cost n p s - incoming n p s := by
  rw [boundary, min_eq_right (incoming_le _ _ _)]

theorem boundary_push {n : ℕ} {p : Path} {a : ℝ} {s : Bits}
    (ha : 0 ≤ a) (hp : 0 ≤ (p 0).1) :
    boundary (n+1) p s a =
      if s 0 then (p 0).2 - min a (p 0).1 +
        boundary n (rest p) (rest s) (max 0 (rest p 0).1)
      else boundary n (rest p) (rest s) (min a (p 0).1) := by
  rw [boundary_full, boundary, cost, incoming]
  cases hs : s 0 with
  | true => simp; ring
  | false =>
    cases hv : picked n (rest s)
    · simp [boundary, incoming_empty (rest p) hv, min_eq_right (le_min ha hp), min_eq_right ha]
    · simp [boundary, min_assoc]

private theorem boundary_delta {n : ℕ} {p : Path} (hp : above n 0 p)
    (s v : Bits) (a : ℝ) :
    boundary n p (either s v) (max 0 (p 0).1) + boundary n p s a ≤
      boundary n p s (max 0 (p 0).1) + boundary n p (either s v) a := by
  have hm := incoming_mono hp (s := s) (v := either s v)
    (fun i hi => by simp [either, hi])
  rw [boundary_full, boundary_full, boundary, boundary]
  by_cases h : a ≤ incoming n p s
  · rw [min_eq_left h, min_eq_left (h.trans hm)]
    linarith
  · rw [min_eq_right (not_le.mp h).le]
    linarith [min_le_right a (incoming n p (either s v))]

theorem boundary_submodular {n : ℕ} {p : Path} (hp : above n 0 p)
    (s v : Bits) {a : ℝ} (ha : 0 ≤ a) :
    boundary n p (either s v) a + boundary n p (both s v) a ≤
      boundary n p s a + boundary n p v a := by
  induction n generalizing p s v a with
  | zero => simp [boundary, cost, incoming]
  | succ n ih =>
    rw [above] at hp
    have hlow := ih hp.2 (rest s) (rest v) (le_min ha hp.1)
    have hhigh := ih hp.2 (rest s) (rest v) (le_max_left 0 (rest p 0).1)
    have hdelta := boundary_delta hp.2 (rest s) (rest v) (min a (p 0).1)
    have hdelta' := boundary_delta hp.2 (rest v) (rest s) (min a (p 0).1)
    rw [either_comm (rest v)] at hdelta'
    have he : rest (either s v) = either (rest s) (rest v) := rfl
    have hb : rest (both s v) = both (rest s) (rest v) := rfl
    simp only [boundary_push ha hp.1, he, hb, show either s v 0 = (s 0 || v 0) from rfl,
      show both s v 0 = (s 0 && v 0) from rfl]
    cases hs : s 0 <;> cases hv : v 0 <;> simp <;> linarith

theorem cost_submodular {n : ℕ} {p : Path} (hp : above n 0 p) (s v : Bits) :
    cost n p (either s v) + cost n p (both s v) ≤ cost n p s + cost n p v := by
  simpa only [boundary_free hp] using boundary_submodular hp s v le_rfl

/-- A fixed left vertex of weight zero is included in every subset. -/
theorem fixed_iff (n : ℕ) (p : Path) (hp : above n 0 p) :
    0 ≤ best n (push (0,0) p) ↔ ∀ s, 0 ≤ cost n p s - incoming n p s := by
  rw [le_best_iff]
  constructor
  · intro h s
    have h' := h (push true s) (by simp [picked])
    simpa [cost, sub_eq_add_neg] using h'
  · intro h s _
    cases hs : s 0
    · simpa [cost, hs] using
        (show 0 ≤ cost n p (rest s) by linarith [h (rest s), incoming_nonneg hp (rest s)])
    · simpa [cost, hs, sub_eq_add_neg] using h (rest s)

end NonlinearEW.Positive
