import NonlinearEW.PositiveObservables

/-!
# Reversing a chain with its fixed endpoint at the right

The terminal vertex is always selected. Removing the last interior
vertex merges its adjacent gaps, and keeping it adds its weight less
the final gap. These are the one-endpoint recursions in reverse order.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive

def reversed {X : Type} [Zero X] (n : ℕ) (p : ℕ → X) : ℕ → X :=
  fun i => if i < n then p (n-1-i) else 0

def revBits (n : ℕ) (s : Bits) : Bits := fun i => s (n-1-i)

def mirror (n : ℕ) (p : Path) :=
  zipRow (reversed n fun i => (p (i+1)).1) (reversed n fun i => (p i).2)

def fromRight (n : ℕ) (p : Path) (s : Bits) :=
  cost (n+1) p (force n s) - (p n).2

def collapse : ℕ → Path → Path
  | 0, p => mergePath p
  | n+1, p => push (p 0) (collapse n (rest p))

theorem collapse_before {n i : ℕ} (h : i < n) (p : Path) : collapse n p i = p i := by
  induction n generalizing i p with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h) (rest p)

theorem collapse_at (n : ℕ) (p : Path) :
    collapse n p n = (min (p n).1 (p (n+1)).1,(p (n+1)).2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (rest p)

theorem reversed_step {X : Type} [Zero X] (n : ℕ) (p : ℕ → X) :
    reversed (n+1) p = push (p n) (reversed n p) := by
  funext i
  cases i with
  | zero => simp [reversed]
  | succ i =>
    simp only [reversed,push,Nat.succ_lt_succ_iff]
    split
    · congr 1
      omega
    · rfl

theorem mirror_step (n : ℕ) (p : Path) :
    mirror (n+1) p = push ((p (n+1)).1,(p n).2) (mirror n p) := by
  rw [mirror,mirror,reversed_step,reversed_step,zip_push]

theorem revBits_step (n : ℕ) (s : Bits) :
    revBits (n+1) s = push (s n) (revBits n s) := by
  funext i
  cases i with
  | zero => simp [revBits]
  | succ i =>
    simp only [revBits,push]
    congr 1
    omega

@[simp] theorem fromRight_zero (p : Path) (s : Bits) : fromRight 0 p s = 0 := by
  simp [fromRight,force,cost,incoming]

private theorem incoming_force_step (n : ℕ) (p : Path) (s : Bits) :
    incoming (n+2) p (force (n+1) s) =
      if s 0 then (p 0).1 else min (p 0).1 (incoming (n+1) (rest p) (force n (rest s))) := by
  rw [force_succ,incoming,push_zero,rest_push,picked_force,ite_eq_left rfl]

private theorem right_step (n : ℕ) (p : Path) (s : Bits) :
    fromRight (n+1) p s =
      fromRight n (rest p) (rest s) +
        if s 0 then (p 0).2 - incoming (n+1) (rest p) (force n (rest s)) else 0 := by
  rw [fromRight,fromRight,force_succ,cost,push_zero,rest_push]
  rw [show rest p n = p (n+1) by rfl]
  ring

theorem fromRight_take {n : ℕ} {s : Bits} (h : s n = true) (p : Path) :
    incoming (n+2) p (force (n+1) s) = incoming (n+1) p (force n s) ∧
    fromRight (n+1) p s = fromRight n p s + ((p n).2 - (p (n+1)).1) := by
  induction n generalizing p s with
  | zero =>
    rw [incoming_force_step,right_step,fromRight_zero,fromRight_zero]
    simp [h,incoming,force,rest]
  | succ n ih =>
    obtain ⟨he,hr⟩ := ih (s := rest s) h (rest p)
    rw [incoming_force_step (n+1),incoming_force_step n p,right_step (n+1),right_step n p,he,hr]
    refine ⟨rfl,?_⟩
    rw [show rest p n = p (n+1) by rfl,show rest p (n+1) = p (n+2) by rfl]
    ring

theorem fromRight_skip {n : ℕ} {s : Bits} (h : s n = false) (p : Path) :
    incoming (n+2) p (force (n+1) s) = incoming (n+1) (collapse n p) (force n s) ∧
    fromRight (n+1) p s = fromRight n (collapse n p) s := by
  induction n generalizing p s with
  | zero =>
    rw [incoming_force_step,right_step,fromRight_zero,fromRight_zero]
    simp [h,incoming,force,collapse,mergePath,rest]
  | succ n ih =>
    obtain ⟨he,hr⟩ := ih (s := rest s) h (rest p)
    rw [incoming_force_step (n+1),incoming_force_step n (collapse _ _),right_step (n+1),
      right_step n (collapse _ _),he,hr,collapse,rest_push,push_zero]
    exact ⟨rfl,rfl⟩


theorem mirror_at {n i : ℕ} (hi : i < n) (p : Path) :
    mirror n p i = ((p (n-i)).1, (p (n-1-i)).2) := by
  simp only [mirror,zipRow,reversed,ite_eq_left hi,show n-1-i+1=n-i by omega]

theorem mirror_collapse (n : ℕ) (p : Path) :
    ∀ i < n, mirror n (collapse n p) i = mergePath (mirror (n+1) p) i := by
  intro i hi
  rw [mirror_at hi]
  cases i with
  | zero =>
    rw [Nat.sub_zero,Nat.sub_zero,collapse_at,collapse_before (by omega),mergePath,push_zero,
      mirror_at (by omega),mirror_at (by omega : 1<n+1)]
    simp [min_comm]
  | succ i =>
    have he : mergePath (mirror (n+1) p) (i+1) = mirror (n+1) p (i+2) := rfl
    rw [he,mirror_at (by omega),collapse_before (by omega),collapse_before (by omega),
      show n+1-(i+2) = n-(i+1) by omega,show n+1-1-(i+2) = n-1-(i+1) by omega]

theorem pinned_take {s : Bits} (hs : s 0 = true) (n : ℕ) (p : Path) :
    pinned (n+1) p s = pinned n (rest p) (rest s) + ((p 0).2-(p 0).1) := by
  rw [pinned,pinned,cost,incoming,ite_eq_left hs,ite_eq_left hs]
  ring

theorem pinned_skip {s : Bits} (hs : s 0 = false) (n : ℕ) (p : Path) :
    pinned (n+1) p s = pinned n (mergePath p) (rest s) := by
  have he : s = push false (rest s) := by
    funext i
    cases i with
    | zero => exact hs
    | succ i => rfl
  cases n with
  | zero => simp [pinned,cost,incoming,picked,hs]
  | succ n => exact (congrArg (pinned _ p) he).trans (pinned_remove _ _ _)

theorem reverse_cost (n : ℕ) (p : Path) (s : Bits) :
    fromRight n p s = pinned n (mirror n p) (revBits n s) := by
  induction n generalizing p with
  | zero => simp [pinned,cost,incoming]
  | succ n ih =>
    rw [revBits_step]
    cases h : s n with
    | true =>
      rw [(fromRight_take h p).2,ih,pinned_take (by rfl),mirror_step,rest_push,rest_push,
        push_zero]
    | false =>
      rw [(fromRight_skip h p).2,ih,pinned_skip (by rfl),rest_push]
      obtain ⟨hi,hc⟩ := path_prefix (mirror_collapse n p) (revBits n s)
      exact congrArg₂ (· - ·) hc hi

theorem revBits_involutive (n : ℕ) (s : Bits) : ∀ i < n, revBits n (revBits n s) i = s i := by
  intro i hi
  unfold revBits
  congr 1
  omega

theorem right_nonneg {n : ℕ} {p : Path} (h : ∀ s, 0 ≤ fromRight n p s) :
    ∀ s, 0 ≤ pinned n (mirror n p) s := by
  intro s
  have hh := h (revBits n s)
  obtain ⟨_,hi,hc⟩ := prefix_congr n (revBits_involutive n s) (mirror n p)
  rwa [reverse_cost,pinned,hi,hc] at hh

end NonlinearEW.Positive
