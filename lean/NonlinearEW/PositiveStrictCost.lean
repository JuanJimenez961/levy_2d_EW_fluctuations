import NonlinearEW.PositiveStrict

/-!
# Margins in every subset inequality

A cost has one size per selected vertex and one gap per consecutive
pair. The comparison allows distinct one-sided errors in the two
types of coordinates. No bound on the gap before the path is needed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

theorem incoming_compare {a : ℝ} {p q : Path} (hx : ∀ i < n, (q i).1 ≤ (p i).1 + a)
    (s : Bits) :
    incoming n q s ≤ incoming n p s + if picked n s then a else 0 := by
  induction n generalizing p q s with
  | zero => simp [incoming,picked]
  | succ n ih =>
    have h₀ := hx 0 (Nat.succ_pos _)
    have h := ih (p := rest p) (q := rest q)
      (fun i hi => hx _ (Nat.succ_lt_succ hi)) (rest s)
    cases hs : s 0
    · cases hp : picked n (rest s)
      · simp [incoming,picked,hs,hp]
      simp only [incoming,picked,hs,hp,Bool.false_or,Bool.false_eq_true,↓reduceIte] at h ⊢
      rw [← min_add_add_right]
      exact min_le_min h₀ h
    · simpa [incoming,picked,hs] using h₀

theorem cost_compare {a c : ℝ} {p q : Path}
    (hx : ∀ i, i+1 < n → (q (i+1)).1 ≤ (p (i+1)).1 + a)
    (hy : ∀ i < n, (p i).2 + c ≤ (q i).2) (s : Bits) :
    cost n p s + ((selected n s).card * (c-a) + if picked n s then a else 0) ≤
      cost n q s := by
  induction n generalizing p q s with
  | zero => simp [cost,selected,picked]
  | succ n ih =>
    have h := ih (p := rest p) (q := rest q)
      (fun i hi => hx _ (Nat.succ_lt_succ hi))
      (fun i hi => hy _ (Nat.succ_lt_succ hi)) (rest s)
    have hi := incoming_compare (n := n) (p := rest p) (q := rest q) (a := a)
      (fun i hi => hx _ (Nat.succ_lt_succ hi)) (rest s)
    have h₀ := hy 0 (Nat.succ_pos _)
    cases hs : s 0
    · simpa [cost,card_selected_succ,picked,hs] using h
    · simp only [cost,card_selected_succ,picked,hs,↓reduceIte,Bool.true_or,
        Nat.cast_add,Nat.cast_one]
      linarith

@[simp] theorem marginPath_gap (τ M b : ℝ) (δ v : Row) (i : ℕ) :
    (marginPath τ M b δ v (i+1)).1 = vertical τ 1 (δ i) - b := rfl

@[simp] theorem marginPath_size (τ M b : ℝ) (δ v : Row) (i : ℕ) :
    (marginPath τ M b δ v i).2 = vertical τ M (v i) - 2*b := by
  cases i <;> rfl

theorem StrictAt.cost_le (h : StrictAt n τ M b δ v)
    {p : Path} (hx : ∀ i < n, (p (i+1)).1 ≤ vertical τ 1 (δ i))
    (hy : ∀ i < n+1, vertical τ M (v i) ≤ (p i).2)
    {s : Bits} (hs : picked (n+1) s) :
    ((selected (n+1) s).card + 1 : ℝ) * b ≤ cost (n+1) p s := by
  have he := cost_compare (p := marginPath τ M b δ v) (q := p)
      (n := n+1) (a := b) (c := 2*b)
      (fun i hi => by simpa using hx i (Nat.lt_of_succ_lt_succ hi))
      (fun i hi => by simpa using hy i hi) s
  rw [ite_eq_left hs] at he
  linarith [le_best_iff.mp h.valid s hs]

theorem StrictAt.cost (h : StrictAt n τ M b δ v) {s : Bits} (hs : picked (n+1) s) :
    ((selected (n+1) s).card + 1 : ℝ) * b ≤
      Positive.cost (n+1) (marginPath τ M 0 δ v) s :=
  h.cost_le (fun i _ => by simp) (fun i _ => by simp) hs

theorem StrictAt.upper (h : StrictAt n τ M b δ v)
    (hτ : 0 < τ) (hb : 0 ≤ b) {i : ℕ} (hi : i < n) : δ i ∈ Set.Ioc 0 1 :=
  ⟨(h.gaps i hi).1, (h.gaps i hi).2.trans (by
    rw [fromLog,one_mul,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg hb hτ.le))⟩

theorem StrictAt.lower (h : StrictAt n τ M b δ v)
    (hτ : 0 < τ) {i : ℕ} (hi : i < n) : b ≤ vertical τ 1 (δ i) := by
  have hδ := h.gaps i hi
  have hz := vertical_fromLog hτ zero_lt_one b
  exact hz.ge.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (one_div_pos.mpr (fromLog_pos zero_lt_one _ _))
      (one_div_le_one_div_of_le hδ.1 hδ.2)) hτ.le)

theorem StrictAt.small_size (h : StrictAt n τ M b δ v)
    (hτ : 0 < τ) (hM : 0 < M) {i : ℕ} (hi : i < n+1) (hv : 0 < v i) :
    v i ≤ fromLog τ M (2*b) := by
  calc
    _ = fromLog τ M (vertical τ M (v i)) := (fromLog_vertical hτ hM hv).symm
    _ ≤ _ := by
      unfold fromLog
      gcongr
      exact h.sizes i hi

end NonlinearEW.Positive
