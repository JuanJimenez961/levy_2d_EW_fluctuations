import NonlinearEW.PositiveBridgeSplit

/-! # Reversing rows and isolating one coordinate -/
open MeasureTheory Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
variable {X : Type}

def insertRow : ℕ → X → (ℕ → X) → ℕ → X
  | 0, x, p => push x p
  | j+1, x, p => push (p 0) (insertRow j x (rest p))

theorem insertRow_apply (j : ℕ) (x : X) (p : ℕ → X) (i : ℕ) :
    insertRow j x p i = if i < j then p i else if i = j then x else p (i-1) := by
  induction j generalizing i p with
  | zero =>
    cases i <;> simp [insertRow,push]
  | succ j ih =>
    cases i with
    | zero => simp [insertRow]
    | succ i =>
      simp only [insertRow,push,ih,Nat.succ_lt_succ_iff,Nat.succ_inj,Nat.add_sub_cancel]
      split_ifs with h h'
      · rfl
      · rfl
      · rw [rest,Nat.sub_add_cancel (by omega)]

@[simp] theorem insertRow_at (j : ℕ) (x : X) (p : ℕ → X) : insertRow j x p j = x := by
  simp [insertRow_apply]

@[simp] theorem erase_insertRow (j : ℕ) (x : X) (p : ℕ → X) :
    eraseRow j (insertRow j x p) = p := by
  funext i
  rw [eraseRow_apply]
  split <;> rw [insertRow_apply] <;> split_ifs <;> first | rfl | omega

@[simp] theorem insert_eraseRow (j : ℕ) (p : ℕ → X) :
    insertRow j (p j) (eraseRow j p) = p := by
  funext i
  rw [insertRow_apply,eraseRow_apply,eraseRow_apply]
  split_ifs <;> congr 1 <;> omega

@[fun_prop] theorem measurable_insertRow [MeasurableSpace X] {A : Type} [MeasurableSpace A]
    (j : ℕ) {x : A → X} {p : A → ℕ → X} (hx : Measurable x) (hp : Measurable p) :
    Measurable fun a => insertRow j (x a) (p a) := by
  induction j generalizing p with
  | zero => exact measurable_row_push hx hp
  | succ j ih =>
    exact measurable_row_push ((measurable_pi_apply 0).comp hp)
      (ih (measurable_row_rest.comp hp))

variable [Zero X]

@[fun_prop] theorem measurable_reversed [MeasurableSpace X] (n : ℕ) :
    Measurable (reversed (X := X) n) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < n
  · simp only [reversed,ite_eq_left hi]
    exact measurable_pi_apply _
  · simp only [reversed,ite_eq_right hi]
    exact measurable_const

theorem reverse_push (n : ℕ) (x : X) (p : ℕ → X) :
    reversed (n+1) (push x p) = paste n (reversed n p) (push x 0) := by
  funext i
  rcases lt_or_ge i n with h|h
  · rw [paste_left h,reversed,ite_eq_left (by omega),reversed,ite_eq_left h,
      show n+1-1-i = (n-1-i)+1 by omega]
    rfl
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [paste_right]
    cases i <;> simp [reversed,push]

variable [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem row_reverse (n : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (reversed n p) ∂rowLaw μ n) = ∫⁻ p, F p ∂rowLaw μ n := by
  induction n generalizing F with
  | zero =>
    rw [rowLaw,lintegral_dirac' _ (by fun_prop),lintegral_dirac' _ hF]
    congr 1
  | succ n ih =>
    have hm {A : Type} [MeasurableSpace A] (k : ℕ)
        {p q : A → ℕ → X} (hp : Measurable p) (hq : Measurable q) :
        Measurable fun a => paste k (p a) (q a) := by
      induction k generalizing p with
      | zero => exact hq
      | succ k ih =>
        exact measurable_row_push ((measurable_pi_apply 0).comp hp)
          (ih (measurable_row_rest.comp hp))
    conv_lhs => rw [row_step n (by fun_prop)]
    conv_rhs =>
      rw [row_paste n 1 hF,lintegral_lintegral_swap (by
        apply Measurable.aemeasurable
        exact hF.comp (hm _ measurable_fst measurable_snd))]
      rw [row_step _ (by
        exact (hF.comp (hm _ measurable_snd measurable_fst)).lintegral_prod_right')]
    refine lintegral_congr fun x => ?_
    simp_rw [reverse_push]
    rw [rowLaw,lintegral_dirac' _ (by
      exact (hF.comp (hm _ measurable_snd
        (measurable_row_push measurable_const measurable_fst))).lintegral_prod_right')]
    exact ih (F := fun p => F (paste n p (push x 0))) (hF.comp
      (hm n measurable_id measurable_const))

theorem row_insert {n j : ℕ} (hj : j ≤ n) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw μ (n+1)) = ∫⁻ x, ∫⁻ p, F (insertRow j x p) ∂rowLaw μ n ∂μ := by
  induction j generalizing n F with
  | zero => exact row_step _ hF
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [row_step _ hF]
      conv_rhs =>
        rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop),
          row_step _ (by fun_prop)]
      refine lintegral_congr fun y => ?_
      rw [ih (Nat.le_of_succ_le_succ hj) (F := fun p => F (push y p)) (by fun_prop),
        lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop)]
      rfl

end NonlinearEW.Positive
