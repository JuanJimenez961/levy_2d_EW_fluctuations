import NonlinearEW.PositiveCost

/-!
# Minimum over all nonempty subsets and splitting at a least gap
-/
open Set
noncomputable section
namespace NonlinearEW.Positive

private def selectors : ℕ → Finset Bits
  | 0 => {nonePicked}
  | n+1 => by
    classical
    exact ((selectors n).image (push false)) ∪ ((selectors n).image (push true))

private theorem paste_selector (n : ℕ) (s : Bits) :
    paste n s nonePicked ∈ selectors n := by
  classical
  induction n generalizing s with
  | zero => simp [paste, selectors]
  | succ n ih =>
    rw [paste, selectors]
    cases h : s 0
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ih (rest s)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih (rest s)))

private theorem truncate (n : ℕ) (p : Path) (s q : Bits) :
    picked n (paste n s q) = picked n s ∧
    incoming n p (paste n s q) = incoming n p s ∧ cost n p (paste n s q) = cost n p s := by
  induction n generalizing s p with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h, i, c⟩ := ih (rest p) (rest s)
    simp [paste, picked, incoming, cost, h, i, c]

private def nonemptyChoices (n : ℕ) :=
  (selectors (n+1)).filter (fun s => picked (n+1) s = true)

private theorem choices_nonempty (n : ℕ) : (nonemptyChoices n).Nonempty := by
  refine ⟨_, Finset.mem_filter.mpr ⟨paste_selector (n+1) (push true nonePicked), ?_⟩⟩
  simp [paste, picked]

/-- Minimum subset cost for a nonempty configuration with `n` internal gaps. -/
def best (n : ℕ) (p : Path) : ℝ :=
  (nonemptyChoices n).inf' (choices_nonempty n) (cost (n+1) p)

theorem best_le {n : ℕ} (p : Path) {s : Bits} (h : picked (n+1) s = true) :
    best n p ≤ cost (n+1) p s := by
  obtain ⟨hp, _, hc⟩ := truncate (n+1) p s nonePicked
  rw [← hc]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨paste_selector _ _, hp.trans h⟩)

theorem best_attained (n : ℕ) (p : Path) :
    ∃ s, picked (n+1) s = true ∧ best n p = cost (n+1) p s := by
  obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_inf' (choices_nonempty n) (cost (n+1) p)
  exact ⟨s, (Finset.mem_filter.mp hs).2, h⟩

theorem le_best_iff {n : ℕ} {p : Path} {u : ℝ} :
    u ≤ best n p ↔ ∀ s, picked (n+1) s = true → u ≤ cost (n+1) p s := by
  constructor
  · exact fun h _ hs => h.trans (best_le p hs)
  · intro h
    obtain ⟨s, hs, e⟩ := best_attained n p
    exact (h s hs).trans e.ge

@[fun_prop] theorem continuous_best (n : ℕ) : Continuous (best n) :=
  Continuous.finset_inf'_apply (choices_nonempty n) (f := fun s p => cost (n+1) p s)
    (fun s _ => continuous_cost _ s)

@[fun_prop] theorem measurable_best (n : ℕ) : Measurable (best n) := (continuous_best n).measurable

theorem best_le_first (n : ℕ) (x y : ℝ) (p : Path) : best n (push (x,y) p) ≤ y := by
  have hs : picked (n+1) (push true nonePicked) = true := by simp [picked]
  have h := best_le (push (x,y) p) hs
  simpa [cost, incoming_empty p (picked_none n)] using h

@[simp] theorem best_single (x y : ℝ) (p : Path) : best 0 (push (x,y) p) = y := by
  refine le_antisymm (best_le_first _ _ _ _) (le_best_iff.mpr ?_)
  intro s hs
  simp [picked] at hs
  simp [cost, hs, incoming]

theorem picked_paste (n m : ℕ) (s q : Bits) :
    picked (n+m) (paste n s q) = (picked n s || picked m q) := by
  induction n generalizing s with
  | zero => simp [paste, picked]
  | succ n ih =>
    rw [Nat.succ_add, paste]
    simp only [picked, push_zero, rest_push, ih, Bool.or_assoc]

theorem incoming_paste {n m : ℕ} {p r : Path} {s q : Bits} {b : ℝ} (h : above n b p)
    (hr : incoming m r q = if picked m q then b else 0) :
    incoming (n+m) (paste n p r) (paste n s q) =
      if picked n s then incoming n p s else if picked m q then b else 0 := by
  induction n generalizing s p with
  | zero => simpa [paste, picked] using hr
  | succ n ih =>
    rw [above] at h
    rw [Nat.succ_add, paste, paste, incoming, push_zero, push_zero, rest_push, rest_push,
      picked_paste, ih h.2, picked, incoming]
    cases hs : s 0 <;> cases hs' : picked n (rest s) <;> cases hq : picked m q <;>
      simp [min_eq_right h.1]

theorem cost_paste {n m : ℕ} {p r : Path} {s q : Bits} {b : ℝ}
    (h : above (n-1) b (rest p)) (hr : incoming m r q = if picked m q then b else 0) :
    cost (n+m) (paste n p r) (paste n s q) = cost n p s + cost m r q -
      if picked n s && picked m q then b else 0 := by
  induction n generalizing s p with
  | zero => simp [paste, picked, cost]
  | succ n ih =>
    have h' : above (n-1) b (rest (rest p)) := by
      cases n with
      | zero => trivial
      | succ n =>
        change above (n+1) b (rest p) at h
        exact (show b ≤ _ ∧ _ from h).2
    change above n b (rest p) at h
    rw [Nat.succ_add, paste, paste, cost, rest_push, rest_push, push_zero, push_zero,
      ih h', incoming_paste h hr, cost, picked]
    cases hs : s 0 <;> cases hs' : picked n (rest s) <;> cases hq : picked m q <;>
      simp
    all_goals try rw [incoming_empty (rest p) hs']
    all_goals ring

/-- Splitting into two nonempty blocks at a gap of height `b`.
Every subset crossing between blocks pays exactly one extra `b`. -/
theorem best_split {i j : ℕ} {p q : Path} {b : ℝ}
    (hp : above i b p) (hq : above j b q) (x y : ℝ) :
    best (i+j+1) (push (0,x) (paste i p (push (b,y) q))) =
      combine b (best i (push (0,x) p)) (best j (push (0,y) q)) := by
  let L := push (0,x) p
  let R := push (0,y) q
  let P := push (0,x) (paste i p (push (b,y) q))
  have hs (s v : Bits) :
      cost (i+j+1+1) P (paste (i+1) s v) = cost (i+1) L s + cost (j+1) R v -
      if picked (i+1) s && picked (j+1) v then b else 0 := by
    have h := cost_paste (n := i+1) (p := L) (s := s) (by exact hp) (incoming_push hq y v)
    rw [cost_push j b 0, show i+1+(j+1) = i+j+1+1 by omega] at h
    exact h
  have pick (s v : Bits) : picked (i+j+1+1) (paste (i+1) s v) =
      (picked (i+1) s || picked (j+1) v) := by
    rw [show i+j+1+1 = i+1+(j+1) by omega, picked_paste]
  apply le_antisymm
  · obtain ⟨s, hsl, eL⟩ := best_attained i L
    obtain ⟨v, hvr, eR⟩ := best_attained j R
    rw [le_combine, eL, eR]
    have h₁ := best_le P (show picked (i+j+1+1) (paste (i+1) s nonePicked) = true by
      simp [pick, hsl])
    have h₂ := best_le P (show picked (i+j+1+1) (paste (i+1) nonePicked v) = true by
      simp [pick, hvr])
    have h₃ := best_le P (show picked (i+j+1+1) (paste (i+1) s v) = true by simp [pick, hsl])
    rw [hs] at h₁ h₂ h₃
    simp [hsl, hvr] at h₁ h₂ h₃
    exact ⟨h₁, h₂, by dsimp [P, L, R] at *; linarith⟩
  · refine le_best_iff.mpr ?_
    intro s h
    obtain ⟨v, e⟩ := paste_self (i+1) s
    rw [← e, pick] at h
    rw [← e, hs]
    cases hl : picked (i+1) s <;> cases hr : picked (j+1) v
    · simp [hl, hr] at h
    · simp only [cost_empty L hl, zero_add, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact (min_le_of_right_le (min_le_left _ _)).trans (best_le R hr)
    · simp only [cost_empty R hr, add_zero, Bool.true_and, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact (min_le_left _ _).trans (best_le L hl)
    · simp only [Bool.true_and, ↓reduceIte]
      exact (min_le_of_right_le (min_le_right _ _)).trans
        (sub_le_sub_right (add_le_add (best_le L hl) (best_le R hr)) b)

theorem fixed_split {i j : ℕ} {p q : Path} {b : ℝ} (hb : 0 ≤ b)
    (hp : above i b p) (hq : above j b q) (y : ℝ) :
    0 ≤ best (i+j+1) (push (0,0) (paste i p (push (b,y) q))) ↔
      0 ≤ best i (push (0,0) p) ∧ b ≤ best j (push (0,y) q) := by
  rw [best_split hp hq, le_combine]
  have h := best_le_first i 0 0 p
  constructor
  · rintro ⟨hl, _, hr⟩
    exact ⟨hl, by linarith⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl, hb.trans hr, by linarith⟩

end NonlinearEW.Positive
