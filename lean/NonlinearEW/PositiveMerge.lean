import NonlinearEW.PositiveRules

/-!
# Removing a vertex

On omitting a vertex, its two adjacent gaps merge by minimum. This
commutes with any further choice of vertices. In the bridge rule the
global minimum is unchanged, even when several gaps attain it.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive

def mergePath (p : Path) : Path :=
  push (min (p 0).1 (p 1).1, (p 1).2) (rest (rest p))

theorem mergePath_snd (p : Path) (i : ℕ) : (mergePath p i).2 = (p (i+1)).2 := by
  cases i <;> rfl

theorem cost_remove (n : ℕ) (p : Path) (s : Bits) :
    cost (n+2) p (push false s) = cost (n+1) (mergePath p) s := by
  rw [cost, push_zero, rest_push, cost, cost]
  simp [mergePath, rest, push]

theorem incoming_remove (n : ℕ) (p : Path) (s : Bits) :
    incoming (n+2) p (push false s) = incoming (n+1) (mergePath p) s := by
  rw [incoming, push_zero, rest_push, incoming, incoming, picked]
  cases hs : s 0 <;> cases ht : picked n (rest s) <;>
    simp [mergePath, rest, min_assoc, show rest s = (fun i => s (i+1)) from rfl]

theorem pinned_remove (n : ℕ) (p : Path) (s : Bits) :
    pinned (n+2) p (push false s) = pinned (n+1) (mergePath p) s := by
  rw [pinned, pinned, incoming_remove, cost_remove]

theorem leastGap_remove (n : ℕ) (p : Path) :
    leastGap (n+1) p = leastGap n (mergePath p) := by
  rw [leastGap, bits_single_succ, incoming_remove, leastGap]

/-- Include the terminal vertex, independently of the bits for free jumps. -/
def force (n : ℕ) (s : Bits) : Bits := fun i => if i = n then true else s i

theorem force_succ (n : ℕ) (s : Bits) :
    force (n+1) s = push (s 0) (force n (rest s)) := by
  funext i
  cases i <;> simp [force, push, rest]

theorem force_bits (n : ℕ) (J : Finset ℕ) :
    force n (bits J) = bits (insert n J) := by
  funext i
  by_cases h : i = n <;> simp [force, bits, h]

def bridgePin (n : ℕ) (p : Path) (s : Bits) := pinned (n+1) p (force n s)

theorem score_bridge {n : ℕ} {p : Path} (h : (p n).2 = 0) (J : Finset ℕ) :
    score .bridge n p J = bridgePin n p (bits J) + leastGap n p := by
  rw [score, bridgePin, force_bits, pinned, pinned, terminal_cost, h, zero_sub, sub_neg_eq_add]
  rfl

theorem bridgePin_zero (p : Path) (s : Bits) : bridgePin 0 p s = (p 0).2 - (p 0).1 := by
  simp [bridgePin, pinned, force, cost, incoming]

theorem bridgePin_skip {s : Bits} (hs : s 0 = false) (n : ℕ) (p : Path) :
    bridgePin (n+1) p s = bridgePin n (mergePath p) (rest s) := by
  rw [bridgePin, force_succ, hs, pinned_remove, bridgePin]

theorem bridgePin_take {s : Bits} (hs : s 0 = true) (n : ℕ) (p : Path) :
    bridgePin (n+1) p s = bridgePin n (rest p) (rest s) + ((p 0).2 - (p 0).1) := by
  rw [bridgePin, force_succ, hs, pinned, incoming, cost, push_zero, rest_push, ite_eq_left rfl,
    ite_eq_left rfl, bridgePin, pinned]
  ring

/-- Deletion at any position preserves every further subset cost. -/
theorem remove_after (i n : ℕ) (p q : Path) (s v : Bits) :
    cost (i + (n+2)) (paste i p q) (paste i s (push false v)) =
      cost (i + (n+1)) (paste i p (mergePath q)) (paste i s v) ∧
    incoming (i + (n+2)) (paste i p q) (paste i s (push false v)) =
      incoming (i + (n+1)) (paste i p (mergePath q)) (paste i s v) := by
  induction i generalizing p s with
  | zero => simpa [paste] using And.intro (cost_remove n q v) (incoming_remove n q v)
  | succ i ih =>
    obtain ⟨hc,hi⟩ := ih (rest p) (rest s)
    rw [Nat.succ_add, Nat.succ_add, paste, paste, paste, paste]
    constructor
    · conv_lhs => rw [cost, rest_push, rest_push, push_zero, push_zero, hc, hi]
      conv_rhs => rw [cost, rest_push, rest_push, push_zero, push_zero]
    · conv_lhs => rw [incoming, rest_push, rest_push, push_zero, push_zero, hi, picked_paste]
      conv_rhs => rw [incoming, rest_push, rest_push, push_zero, push_zero, picked_paste]
      rw [show picked (n+2) (push false v) = picked (n+1) v by rw [picked]; simp]

end NonlinearEW.Positive
