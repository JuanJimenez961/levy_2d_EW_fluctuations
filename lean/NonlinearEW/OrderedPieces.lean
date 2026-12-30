import NonlinearEW.OrderedIntegral

/-!
# Concatenating kernels across a time cut

The first path lies strictly later than the second. The support condition
is imposed only at nonzero kernel values. This keeps it stable under
truncation and extension by zero.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {A B : Set (Atom X)} {p q : Path X} {z : Atom X} {u r : ℝ}

section
variable {Y Z : Type*} [Zero Y] [Zero Z]

def front (k : ℕ) (p : Path X) : Path X := fun i => if i < k then p i else 0

def back (k : ℕ) (p : Path X) : Path X := fun i => p (k+i)

def splice : ℕ → Path X → Path X → Path X
  | 0, _, q => q
  | k+1, p, q => push (p 0) (splice k (rest p) q)

def Inside (k : ℕ) (A : Set (Atom X)) (F : Path X → Y) :=
  ∀ p, F p ≠ 0 → ∀ i < k, p i ∈ A

def future (s : ℝ) : Set (Atom X) := {z | s < z.1}

omit [MeasurableSpace X] in
@[simp] lemma front_zero (p : Path X) : front 0 p = 0 := by ext i <;> simp [front]

omit [MeasurableSpace X] in
@[simp] lemma front_push (k : ℕ) (z : Atom X) (p : Path X) :
    front (k+1) (push z p) = push z (front k p) := by
  funext i
  cases i with
  | zero => simp [front,push]
  | succ i =>
    change (if i+1 < k+1 then p i else 0) = (if i < k then p i else 0)
    simp

omit [MeasurableSpace X] [Zero X] in
@[simp] lemma back_zero (p : Path X) : back 0 p = p := by
  funext i
  simp [back]

omit [MeasurableSpace X] [Zero X] in
@[simp] lemma back_push (k : ℕ) (z : Atom X) (p : Path X) :
    back (k+1) (push z p) = back k p := by
  funext i
  simp only [back,Nat.succ_add]
  rfl

omit [MeasurableSpace X] in
@[simp] lemma front_splice (k : ℕ) (p q : Path X) :
    front k (splice k p q) = front k p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have he : push (p 0) (rest p) = p := by funext i; cases i <;> rfl
    rw [splice, front_push, ih, ← front_push, he]

omit [MeasurableSpace X] [Zero X] in
@[simp] lemma back_splice (k : ℕ) (p q : Path X) : back k (splice k p q) = q := by
  induction k generalizing p with
  | zero => simp [splice]
  | succ k ih => simp [splice,ih]

omit [MeasurableSpace X] in
@[simp] lemma splice_front_back (k : ℕ) (p : Path X) : splice k (front k p) (back k p) = p := by
  induction k generalizing p with
  | zero => simp [splice]
  | succ k ih =>
    have he : push (p 0) (rest p) = p := by funext i; cases i <;> rfl
    conv_lhs => rw [← he,front_push,back_push,splice]
    change push (p 0) (splice k (front k (rest p)) (back k (rest p))) = p
    rw [ih,he]

@[fun_prop] theorem measurable_front (k : ℕ) : Measurable (front k (X:=X)) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < k
  · simpa only [front,ite_eq_left hi] using measurable_pi_apply (X:=fun _ : ℕ => Atom X) i
  · simp only [front,ite_eq_right hi]
    exact measurable_const

omit [Zero X] in
@[fun_prop] theorem measurable_back (k : ℕ) : Measurable (back k (X:=X)) :=
  Measurable.of_eval fun i => measurable_pi_apply (k+i)

omit [Zero X] in
@[fun_prop] theorem measurable_splice {D : Type*} [MeasurableSpace D] (k : ℕ)
    {p q : D → Path X} (hp : Measurable p) (hq : Measurable q) :
    Measurable fun a => splice k (p a) (q a) := by
  induction k generalizing p with
  | zero => exact hq
  | succ k ih =>
    exact measurable_push ((measurable_pi_apply 0).comp hp) (ih (measurable_rest.comp hp))

omit [MeasurableSpace X] [Zero X] in
lemma Inside.mono {f : Path X → Y} (h : Inside k A f) (h' : A ⊆ B) : Inside k B f :=
  fun p hp i hi => h' (h p hp i hi)

omit [MeasurableSpace X] [Zero X] in
lemma Inside.of_nonzero {f : Path X → Y} {g : Path X → Z}
    (h : Inside k A f) (hg : ∀ p, g p ≠ 0 → f p ≠ 0) : Inside k A g :=
  fun p hp => h p (hg p hp)

omit [MeasurableSpace X] [Zero X] in
lemma Inside.head {f : Path X → Y} (h : Inside (k+1) A f) (hp : f p ≠ 0) : p 0 ∈ A :=
  h p hp _ (Nat.succ_pos _)

omit [MeasurableSpace X] [Zero X] in
lemma Inside.push {f : Path X → Y} (h : Inside (k+1) A f) (z : Atom X) :
    Inside k A fun q => f (Positive.push z q) :=
  fun _ hq i hi => h _ hq (i+1) (Nat.succ_lt_succ hi)

omit [MeasurableSpace X] [Zero X] in
lemma Inside.vanish {f : Path X → Y} (h : Inside (k+1) A f) (hz : z ∉ A) (p : Path X) :
    f (Positive.push z p) = 0 :=
  by_contra fun hn => hz (h.head hn)

omit [MeasurableSpace X] [Zero X] in
lemma Inside.slice (h : Inside (k+1) A F) (z : Atom X) : Inside k A (Ordered.slice F z) :=
  h.push z

omit [MeasurableSpace X] [Zero X] in
lemma Inside.slice_zero (h : Inside (k+1) A F) (hz : z ∉ A) : Ordered.slice F z = 0 :=
  funext (h.vanish hz)

end

/-- Concatenate two kernels, putting later jumps first. -/
def concat (k : ℕ) (F G : Path X → ℝ) (p : Path X) := F (front k p) * G (back k p)

lemma measurable_concat (k : ℕ) (hF : Measurable F) (hG : Measurable G) :
    Measurable (concat k F G) :=
  (hF.comp (measurable_front k)).mul (hG.comp (measurable_back k))

omit [MeasurableSpace X] in
lemma slice_concat (k : ℕ) (F G : Path X → ℝ) (z : Atom X) :
    slice (concat (k+1) F G) z = concat k (slice F z) G := by
  funext p
  simp only [slice,concat,front_push,back_push]

omit [MeasurableSpace X] in
lemma Inside.concat (hf : Inside k A F) (hg : Inside l A G) :
    Inside (k+l) A (Ordered.concat k F G) := by
  intro q hq i hi
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hq
  by_cases h : i < k
  · simpa only [front,ite_eq_left h] using hf _ h₁ i h
  · have hh := hg _ h₂ (i-k) (by omega)
    simpa only [back,Nat.add_sub_of_le (le_of_not_gt h)] using hh

end NonlinearEW.Ordered
