import NonlinearEW.PositiveMerge

/-!
# Merged time gaps and their reciprocal bounds

There are `n+1` positive lengths for `n` free vertices between fixed
endpoints. Omitting the first free vertex adds its adjacent lengths.
The corresponding height is their minimum. Multiplying the two error
factors keeps a valid bound for the reciprocal of the sum.
-/
open Finset Real
noncomputable section
namespace NonlinearEW.Positive

abbrev Row := ℕ → ℝ

def addFirst (δ : Row) : Row := push (δ 0 + δ 1) (rest (rest δ))

def mulFirst (r : Row) : Row := push (r 0 * r 1) (rest (rest r))

def span (n : ℕ) (δ : Row) := ∑ i ∈ range (n+1), δ i

def overhead (n : ℕ) (r : Row) := ∏ i ∈ range (n+1), r i

@[simp] theorem span_zero (δ : Row) : span 0 δ = δ 0 := by simp [span]
@[simp] theorem overhead_zero (r : Row) : overhead 0 r = r 0 := by simp [overhead]

theorem span_succ (n : ℕ) (δ : Row) : span (n+1) δ = δ 0 + span n (rest δ) := by
  rw [span, sum_range_succ', add_comm]
  rfl

theorem overhead_succ (n : ℕ) (r : Row) : overhead (n+1) r = r 0 * overhead n (rest r) := by
  rw [overhead, prod_range_succ', mul_comm]
  rfl

theorem span_skip (n : ℕ) (δ : Row) : span n (addFirst δ) = span (n+1) δ := by
  cases n with
  | zero => rw [span_zero, span_succ, span_zero]; rfl
  | succ n =>
    rw [span_succ, span_succ (n+1), span_succ n (rest δ), addFirst, push_zero,
      rest_push, add_assoc]
    rfl

theorem overhead_skip (n : ℕ) (r : Row) : overhead n (mulFirst r) = overhead (n+1) r := by
  cases n with
  | zero => rw [overhead_zero, overhead_succ, overhead_zero]; rfl
  | succ n =>
    rw [overhead_succ, overhead_succ (n+1), overhead_succ n (rest r), mulFirst, push_zero,
      rest_push, mul_assoc]
    rfl

/-- Product of selected sizes divided by the product of merged lengths.
The terminal gap is always retained. -/
def traversal : ℕ → Row → Row → Bits → ℝ
  | 0, δ, _, _ => (δ 0)⁻¹
  | n+1, δ, v, s => if s 0 then v 0 * (δ 0)⁻¹ * traversal n (rest δ) (rest v) (rest s)
      else traversal n (addFirst δ) (rest v) (rest s)

structure Cover (τ M : ℝ) (n : ℕ) (p : Path) (δ v r : Row) : Prop where
  length : ∀ i ≤ n, 0 < δ i
  extra : ∀ i ≤ n, 1 ≤ r i
  reciprocal : ∀ i ≤ n, (δ i)⁻¹ ≤ r i * exp ((p i).1 / τ)
  size : ∀ i < n, v i = M * exp (-(p i).2 / τ)
  terminal : (p n).2 = 0

variable {τ M : ℝ} {n : ℕ} {p : Path} {δ v r : Row}

theorem Cover.drop (h : Cover τ M (n+1) p δ v r) :
    Cover τ M n (rest p) (rest δ) (rest v) (rest r) where
  length i hi := h.length (i+1) (Nat.succ_le_succ hi)
  extra i hi := h.extra (i+1) (Nat.succ_le_succ hi)
  reciprocal i hi := h.reciprocal (i+1) (Nat.succ_le_succ hi)
  size i hi := h.size (i+1) (Nat.succ_lt_succ hi)
  terminal := h.terminal

theorem Cover.merge (h : Cover τ M (n+1) p δ v r) :
    Cover τ M n (mergePath p) (addFirst δ) (rest v) (mulFirst r) where
  length i hi := by
    cases i with
    | zero => exact add_pos (h.length 0 (by omega)) (h.length 1 (by omega))
    | succ i => exact h.length (i+2) (by omega)
  extra i hi := by
    cases i with
    | zero => exact one_le_mul_of_one_le_of_one_le (h.extra 0 (by omega)) (h.extra 1 (by omega))
    | succ i => exact h.extra (i+2) (by omega)
  reciprocal i hi := by
    cases i with
    | succ i => exact h.reciprocal (i+2) (by omega)
    | zero =>
      have h₀ := h.length 0 (by omega)
      have h₁ := h.length 1 (by omega)
      have hr₀ := h.extra 0 (by omega)
      have hr₁ := h.extra 1 (by omega)
      rw [addFirst, mulFirst, mergePath, push_zero, push_zero, push_zero]
      rcases le_total (p 0).1 (p 1).1 with h' | h'
      · rw [min_eq_left h']
        exact (inv_anti₀ h₀ (le_add_of_nonneg_right h₁.le)).trans
          ((h.reciprocal 0 (by omega)).trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (zero_le_one.trans hr₀) hr₁) (exp_pos _).le))
      · rw [min_eq_right h']
        exact (inv_anti₀ h₁ (le_add_of_nonneg_left h₀.le)).trans
          ((h.reciprocal 1 (by omega)).trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (zero_le_one.trans hr₁) hr₀) (exp_pos _).le))
  size i hi := by rw [mergePath_snd]; exact h.size _ (Nat.succ_lt_succ hi)
  terminal := by rw [mergePath_snd]; exact h.terminal

theorem Cover.overhead_pos (h : Cover τ M n p δ v r) : 0 < overhead n r :=
  prod_pos (fun i hi => zero_lt_one.trans_le (h.extra i (mem_range_succ_iff.mp hi)))

theorem Cover.traversal_pos (hM : 0 < M) (h : Cover τ M n p δ v r) (s : Bits) :
    0 < traversal n δ v s := by
  induction n generalizing p δ v r s with
  | zero => exact inv_pos.mpr (h.length 0 le_rfl)
  | succ n ih =>
    rw [traversal]
    split
    · rw [h.size 0 (Nat.succ_pos _)]
      exact mul_pos (mul_pos (mul_pos hM (exp_pos _)) (inv_pos.mpr (h.length _ (by omega))))
        (ih h.drop _)
    · exact ih h.merge _

def budget (τ M : ℝ) (n : ℕ) (p : Path) (r : Row) (s : Bits) :=
  M ^ n * overhead n r * exp (-bridgePin n p s / τ)

theorem Cover.budget_pos (hM : 0 < M) (h : Cover τ M n p δ v r) (s : Bits) :
    0 < budget τ M n p r s :=
  mul_pos (mul_pos (pow_pos hM _) h.overhead_pos) (exp_pos _)

theorem budget_skip (hM : 1 ≤ M) (h : Cover τ M (n+1) p δ v r)
    {s : Bits} (hs : s 0 = false) :
    budget τ M n (mergePath p) (mulFirst r) (rest s) ≤ budget τ M (n+1) p r s := by
  rw [budget, budget, bridgePin_skip hs, overhead_skip, pow_succ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hM) _) hM) h.overhead_pos.le)
    (exp_pos _).le

theorem budget_take (h : Cover τ M (n+1) p δ v r) {s : Bits} (hs : s 0 = true) :
    budget τ M (n+1) p r s =
      v 0 * (r 0 * exp ((p 0).1 / τ)) * budget τ M n (rest p) (rest r) (rest s) := by
  rw [budget, budget, bridgePin_take hs, overhead_succ, h.size 0 (Nat.succ_pos _), pow_succ]
  rw [show -(bridgePin n (rest p) (rest s) + ((p 0).2 - (p 0).1)) / τ =
    -(p 0).2 / τ + (p 0).1 / τ + -bridgePin n (rest p) (rest s) / τ by ring,
    exp_add, exp_add]
  ring

end NonlinearEW.Positive
