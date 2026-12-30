import NonlinearEW.OrderedPhysical

/-!
# The point cutoff under concatenation

The pinned cost of a concatenation is at least the sum of its pinned
costs. If the first selected vertex after the cut has a longer incoming
gap after merging, its charged height can only decrease.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}

section

variable {P Q : Positive.Path}

/-- Drop the first k entries of a row. -/
def skip {D : Type} (k : ℕ) (f : ℕ → D) (i : ℕ) := f (k+i)

lemma incoming_extension (hp : picked k S = true) (l : ℕ) (P : Positive.Path) :
    picked (k+l) S = true ∧ incoming (k+l) P S = incoming k P S := by
  induction k generalizing S P with
  | zero => simp [picked] at hp
  | succ k ih =>
    by_cases hs : S 0 = true
    · simp [Nat.succ_add,picked,incoming,hs]
    have hs' : picked k (rest S) = true := by simpa [picked,hs] using hp
    obtain ⟨h₁,h₂⟩ := ih hs' (rest P)
    simp [Nat.succ_add,picked,incoming,hs,hs',h₁,h₂]

def pinStep (k : ℕ) (P : Positive.Path) (S : Bits) :=
  if S 0 then (P 0).2 - (P 0).1 else
    if picked k (rest S) then max (incoming k (rest P) (rest S) - (P 0).1) 0 else 0

lemma pinned_step (k : ℕ) (P : Positive.Path) (S : Bits) :
    pinned (k+1) P S = pinned k (rest P) (rest S) + pinStep k P S := by
  cases hs : S 0
  · cases hp : picked k (rest S)
    · simp [pinned,pinStep,cost,incoming,hs,hp,Positive.incoming_empty _ hp]
    · simp only [pinned,pinStep,cost,incoming,hs,hp,Bool.false_eq_true,↓reduceIte,add_zero]
      rcases le_total (P 0).1 (incoming k (rest P) (rest S)) with h | h
      · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · simp [pinned,pinStep,cost,incoming,hs]
    ring

lemma pinStep_mono (k l : ℕ) (P : Positive.Path) (S : Bits) :
    pinStep k P S ≤ pinStep (k+l) P S := by
  cases h : S 0
  · cases hp : picked k (rest S)
    · simp only [pinStep,h,hp,Bool.false_eq_true,↓reduceIte]
      split
      · exact le_max_right _ _
      exact le_rfl
    · obtain ⟨h₁,h₂⟩ := incoming_extension hp l (rest P)
      simp [pinStep,h,hp,h₁,h₂]
  · simp [pinStep,h]

theorem pinned_super (k l : ℕ) (P : Positive.Path) (S : Bits) :
    pinned k P S + pinned l (skip k P) (skip k S) ≤ pinned (k+l) P S := by
  induction k generalizing P S with
  | zero => simp [pinned,cost,incoming,show skip 0 P = P by ext i <;> simp [skip],
      show skip 0 S = S by funext i; simp [skip]]
  | succ k ih =>
    rw [Nat.succ_add,pinned_step,pinned_step]
    have he {D : Type} (f : ℕ → D) : skip (k+1) f = skip k (rest f) := by
      funext i
      simp [skip,rest,Nat.succ_add]
    rw [he P,he S,add_right_comm]
    exact add_le_add (ih (rest P) (rest S)) (pinStep_mono k l P S)

theorem pin_congr (h : ∀ i < k, P i = Q i) (S : Bits) :
    incoming k P S = incoming k Q S ∧ pinned k P S = pinned k Q S := by
  induction k generalizing P Q S with
  | zero => simp [pinned,cost,incoming]
  | succ k ih =>
    obtain ⟨hi,hp⟩ := ih (P:=rest P) (Q:=rest Q)
      (fun i hi => h _ (Nat.succ_lt_succ hi)) (rest S)
    simp only [pinned_step,pinStep,incoming,h 0 (Nat.succ_pos _),hi,hp,and_self]

end

def lag (s : ℝ) (p : Path Plane) : ℕ → ℝ
  | 0 => s - (p 0).1
  | i+1 => (p i).1 - (p (i+1)).1

def survey (τ M β s : ℝ) (p : Path Plane) (E : Row) : Positive.Path :=
  fun i => (height τ (lag s p i) (E i),vertical τ M (β * (p i).2.2))

def release (k : ℕ) (s : ℝ) (p : Path Plane) : ℝ :=
  if k = 0 then s else (p (k-1)).1

lemma survey_front (τ M β s : ℝ) (k : ℕ) (p : Path Plane) (E : Row) (i : ℕ) (hi : i < k) :
    survey τ M β s (front k p) E i = survey τ M β s p E i := by
  have he : lag s (front k p) i = lag s p i := by
    cases i with
    | zero => simp [lag,front,hi]
    | succ i => simp [lag,front,hi,Nat.lt_of_succ_lt hi]
  simp [survey,he,front,hi]

lemma survey_back (τ M β s : ℝ) (k : ℕ) (p : Path Plane) (E : Row) :
    skip k (survey τ M β s p E) =
      survey τ M β (release k s p) (back k p) (skip k E) := by
  funext i
  have he : lag s p (k+i) = lag (release k s p) (back k p) i := by
    cases i with
    | zero => cases k <;> simp [lag,release,back]
    | succ i => simp [lag,back,Nat.add_assoc]
  simp only [skip,survey,he,back]

lemma survey_coords (τ M β s : ℝ) (k : ℕ) (p : Path Plane) (E : Row) (i : ℕ) (hi : i < k) :
    survey τ M β s p E i =
      coords k τ M (lengths k s (clockRow p)) (sizeRow β p) E i := by
  have he : lengths k s (clockRow p) i = lag s p i := by
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => rfl
      | succ i => exact lengths_inner s (clockRow p) (Nat.lt_of_succ_lt_succ hi)
  simp [survey,coords,hi,he,sizeRow]

end NonlinearEW.Ordered
