import NonlinearEW.PositiveCollision

/-!
# Ordered configurations and costs of all subsets

Each entry of a path is the pair (incoming gap, vertex weight).
Only a specified finite prefix is read. The incoming gap of the very
first vertex is immaterial. The bit stream of selected vertices is
arbitrary. In particular, no restriction to contiguous subsets is made.
-/
open Set
noncomputable section
namespace NonlinearEW.Positive

abbrev Step := ℝ × ℝ
abbrev Path := ℕ → Step
abbrev Bits := ℕ → Bool

def push {α : Type} (a : α) (p : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => p n

def rest {α : Type} (p : ℕ → α) (i : ℕ) := p (i+1)

def paste {α : Type} : ℕ → (ℕ → α) → (ℕ → α) → ℕ → α
  | 0, _, q => q
  | n + 1, p, q => push (p 0) (paste n (rest p) q)

@[simp] theorem push_zero {α : Type} (a : α) (p : ℕ → α) : push a p 0 = a := rfl
@[simp] theorem rest_push {α : Type} (a : α) (p : ℕ → α) : rest (push a p) = p := rfl

theorem paste_self (n : ℕ) (p : Bits) : ∃ q, paste n p q = p := by
  induction n generalizing p with
  | zero => exact ⟨p, rfl⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (rest p)
    refine ⟨q, ?_⟩
    rw [paste, hq]
    funext i
    cases i <;> rfl

@[fun_prop] theorem continuous_push {X : Type} [TopologicalSpace X] {a : X → Step} {p : X → Path}
    (ha : Continuous a) (hp : Continuous p) : Continuous (fun x => push (a x) (p x)) := by
  refine continuous_pi fun i => ?_
  cases i with
  | zero => exact ha
  | succ i => exact (continuous_apply i).comp hp

@[fun_prop] theorem continuous_rest : Continuous (rest (α := Step)) :=
  continuous_pi fun i => continuous_apply (i+1)

@[fun_prop] theorem continuous_paste {X : Type} [TopologicalSpace X] (n : ℕ) {p q : X → Path}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x => paste n (p x) (q x)) := by
  induction n generalizing p with
  | zero => exact hq
  | succ n ih =>
    simp only [paste]
    exact continuous_push ((continuous_apply 0).comp hp) (ih (continuous_rest.comp hp))

@[fun_prop] theorem measurable_push {X : Type} [MeasurableSpace X] {a : X → Step} {p : X → Path}
    (ha : Measurable a) (hp : Measurable p) : Measurable (fun x => push (a x) (p x)) :=
  (show Continuous (fun a : Step × Path => push a.1 a.2) by fun_prop).measurable.comp (ha.prodMk hp)

@[fun_prop] theorem measurable_paste {X : Type} [MeasurableSpace X] (n : ℕ) {p q : X → Path}
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => paste n (p x) (q x)) :=
  (show Continuous (fun a : Path × Path => paste n a.1 a.2) by fun_prop).measurable.comp (hp.prodMk hq)

/-- All incoming gaps in the prefix have height at least `t`. -/
def above : ℕ → ℝ → Path → Prop
  | 0, _, _ => True
  | n+1, t, p => t ≤ (p 0).1 ∧ above n t (rest p)

theorem above_mono {n : ℕ} {t b : ℝ} {p : Path} (h : above n b p) (ht : t ≤ b) :
    above n t p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [above] at h ⊢
    exact ⟨ht.trans h.1, ih h.2⟩

theorem above_paste (n m : ℕ) (t : ℝ) (p q : Path) :
    above (n + m) t (paste n p q) ↔ above n t p ∧ above m t q := by
  induction n generalizing p with
  | zero => simp [above, paste]
  | succ n ih =>
    rw [Nat.succ_add, paste]
    simp only [above, push_zero, rest_push, ih, and_assoc]

theorem measurableSet_above {X : Type} [MeasurableSpace X] (n : ℕ)
    {t : X → ℝ} {p : X → Path} (ht : Measurable t) (hp : Measurable p) :
    MeasurableSet {x | above n (t x) (p x)} := by
  induction n generalizing p with
  | zero => simp [above]
  | succ n ih =>
    simp only [above, ofPred_and]
    exact (measurableSet_le ht ((measurable_pi_apply 0).comp hp).fst).inter
      (ih (continuous_rest.measurable.comp hp))

def picked : ℕ → Bits → Bool
  | 0, _ => false
  | n+1, s => s 0 || picked n (rest s)

/-- Minimum of the incoming gaps through the first selected vertex,
or zero for the empty subset. -/
def incoming : ℕ → Path → Bits → ℝ
  | 0, _, _ => 0
  | n+1, p, s =>
    if s 0 then (p 0).1
    else if picked n (rest s) then min (p 0).1 (incoming n (rest p) (rest s)) else 0

/-- Sum of the selected weights minus one intervening minimum
for each pair of consecutive selected vertices. -/
def cost : ℕ → Path → Bits → ℝ
  | 0, _, _ => 0
  | n+1, p, s => cost n (rest p) (rest s) +
    if s 0 then (p 0).2 - incoming n (rest p) (rest s) else 0

theorem incoming_empty {n : ℕ} {s : Bits} (p : Path) (h : picked n s = false) :
    incoming n p s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp [picked] at h
    simp [incoming, h]

theorem cost_empty {n : ℕ} {s : Bits} (p : Path) (h : picked n s = false) :
    cost n p s = 0 := by
  induction n generalizing p s with
  | zero => rfl
  | succ n ih =>
    simp [picked] at h
    simp [cost, h, ih (rest p) h.2]

def nonePicked : Bits := fun _ => false

@[simp] theorem picked_none (n : ℕ) : picked n nonePicked = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [picked, show rest nonePicked = nonePicked from rfl,
      show nonePicked 0 = false from rfl, Bool.false_or] using ih

@[simp] theorem cost_none (n : ℕ) (p : Path) : cost n p nonePicked = 0 :=
  cost_empty p (picked_none n)

theorem incoming_ge {n : ℕ} {p : Path} {b : ℝ} (hp : above n b p)
    {s : Bits} (hs : picked n s = true) : b ≤ incoming n p s := by
  induction n generalizing s p with
  | zero => simp [picked] at hs
  | succ n ih =>
    rw [above] at hp
    rw [incoming]
    cases h : s 0 with
    | true => simpa using hp.1
    | false =>
      simp [picked, h] at hs
      simpa [hs] using le_min hp.1 (ih hp.2 hs)

theorem incoming_push {n : ℕ} {p : Path} {b : ℝ} (hp : above n b p)
    (y : ℝ) (s : Bits) :
    incoming (n+1) (push (b,y) p) s = if picked (n+1) s then b else 0 := by
  cases hs : s 0 <;> cases ht : picked n (rest s) <;> simp [picked, incoming, hs, ht]
  exact incoming_ge hp ht

theorem cost_push (n : ℕ) (b x y : ℝ) (p : Path) (s : Bits) :
    cost (n+1) (push (b,y) p) s = cost (n+1) (push (x,y) p) s := by
  simp [cost]

theorem continuous_incoming (n : ℕ) (s : Bits) : Continuous (fun p => incoming n p s) := by
  induction n generalizing s with
  | zero => exact continuous_const
  | succ n ih =>
    have hi : Continuous (fun p => incoming n (rest p) (rest s)) :=
      (ih (rest s)).comp continuous_rest
    cases h : s 0 <;> cases h' : picked n (rest s) <;> simp [incoming, h, h'] <;> fun_prop

theorem continuous_cost (n : ℕ) (s : Bits) : Continuous (fun p => cost n p s) := by
  induction n generalizing s with
  | zero => exact continuous_const
  | succ n ih =>
    have hi : Continuous (fun p => incoming n (rest p) (rest s)) :=
      (continuous_incoming n (rest s)).comp continuous_rest
    have hc : Continuous (fun p => cost n (rest p) (rest s)) :=
      (ih (rest s)).comp continuous_rest
    cases h : s 0 <;> simp [cost, h] <;> fun_prop

end NonlinearEW.Positive
