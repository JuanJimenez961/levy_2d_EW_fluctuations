import NonlinearEW.PositiveSelection

/-!
# Measurability of the cutoff and its signed differences

All auxiliary expectations are finite products of independent
unit exponential laws. The extra terminal mark is harmless in the
one-endpoint and free conventions.
-/
open MeasureTheory Set Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

section Measurable
variable {X : Type} [MeasurableSpace X]

@[fun_prop] theorem measurable_coords (n : ℕ)
    {τ M : X → ℝ} {δ v E : X → Row}
    (hτ : Measurable τ) (hM : Measurable M)
    (hd : Measurable δ) (hv : Measurable v) (he : Measurable E) :
    Measurable fun a => coords n (τ a) (M a) (δ a) (v a) (E a) := by
  apply Measurable.of_eval
  intro i
  unfold coords height vertical
  by_cases hi : i < n <;> simp only [hi,↓reduceIte] <;> fun_prop

@[fun_prop] theorem measurable_flag {s : X → Finset ℕ → ℝ} (U : Finset ℕ)
    (hs : ∀ J, Measurable fun a => s a J) :
    Measurable fun a => flag (s a) U := by
  have hm : MeasurableSet {a | ∀ J ∈ U.powerset, 0 ≤ s a J} := by
    simp_rw [ofPred_forall]
    exact MeasurableSet.iInter fun J =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hs J)
  exact Measurable.ite hm measurable_const measurable_const

@[fun_prop] theorem measurable_defect {s : X → Finset ℕ → ℝ} (U : Finset ℕ)
    (hs : ∀ J, Measurable fun a => s a J) :
    Measurable fun a => defect (s a) U := by
  unfold defect delta
  exact Finset.measurable_fun_sum _ fun J _ => measurable_const.mul (measurable_flag J hs)

@[fun_prop] theorem measurable_score (e : Ends) (n : ℕ) (J : Finset ℕ)
    {p : X → Path} (hp : Measurable p) : Measurable fun a => score e n (p a) J :=
  (continuous_score e n J).measurable.comp hp

@[fun_prop] theorem measurable_span (n : ℕ) : Measurable (span n) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

@[fun_prop] theorem measurable_overhead (n : ℕ) : Measurable (overhead n) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i

@[fun_prop] theorem measurable_addFirst : Measurable addFirst := by
  unfold addFirst
  fun_prop

@[fun_prop] theorem measurable_traversal (n : ℕ) (s : Bits) {δ v : X → Row}
    (hd : Measurable δ) (hv : Measurable v) :
    Measurable fun a => traversal n (δ a) (v a) s := by
  induction n generalizing s δ v with
  | zero => simp only [traversal]; fun_prop
  | succ n ih =>
    by_cases h : s 0
    · simp only [traversal,ite_eq_left h]
      exact (((measurable_pi_apply 0).comp hv).mul ((measurable_pi_apply 0).comp hd).inv).mul
        (ih _ (measurable_row_rest.comp hd) (measurable_row_rest.comp hv))
    · simp only [traversal,ite_eq_right h]
      exact ih _ (measurable_addFirst.comp hd) (measurable_row_rest.comp hv)

end Measurable

def ratio (e : Ends) (n : ℕ) (t : ℝ) (J : Finset ℕ) (u v : Row) :=
  if e = .bridge then t * traversal n (lengths n t u) v (bits J) else 1

theorem ratio_bridge (n : ℕ) (t : ℝ) (u v : Row) {J : Finset ℕ} (hJ : J ⊆ range n) :
    ratio .bridge n t J u v =
      t * (∏ i ∈ J, v i) /
        (∏ i ∈ range (J.card+1), lengths J.card t (subrow n u (bits J)) i) := by
  rw [ratio,ite_eq_left rfl,traversal_ratio n t u v hJ,mul_div_assoc]

/-- Admissibility indicator for the full collection. -/
def checkPath (e : Ends) (n : ℕ) (τ M t : ℝ) (u v E : Row) :=
  flag (score e n (coords n τ M (lengths n t u) v E)) (range n)

/-- Top signed difference of admissibility. -/
def signedCheck (e : Ends) (n : ℕ) (τ M t : ℝ) (u v E : Row) :=
  defect (score e n (coords n τ M (lengths n t u) v E)) (range n)

def badWeight (e : Ends) (n : ℕ) (τ M t q : ℝ) (J : Finset ℕ) (u v E : Row) :=
  if signedCheck e n τ M t u v E ≠ 0 then ENNReal.ofReal (ratio e n t J u v ^ q) else 0

section
variable {X : Type} [MeasurableSpace X] {τ M t q : X → ℝ} {u v E : X → Row}

@[fun_prop] theorem measurable_ratio (e : Ends) (n : ℕ) (J : Finset ℕ)
    (ht : Measurable t) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => ratio e n (t a) J (u a) (v a) := by
  by_cases h : e = .bridge <;> simp only [ratio,h,↓reduceIte] <;> fun_prop

@[fun_prop] theorem measurable_checkPath (e : Ends) (n : ℕ)
    (hτ : Measurable τ) (hM : Measurable M) (ht : Measurable t)
    (hu : Measurable u) (hv : Measurable v) (he : Measurable E) :
    Measurable fun a => checkPath e n (τ a) (M a) (t a) (u a) (v a) (E a) :=
  measurable_flag _ fun J => measurable_score e n J (measurable_coords n hτ hM
    (measurable_lengths n ht hu) hv he)

@[fun_prop] theorem measurable_signedCheck (e : Ends) (n : ℕ)
    (hτ : Measurable τ) (hM : Measurable M) (ht : Measurable t)
    (hu : Measurable u) (hv : Measurable v) (he : Measurable E) :
    Measurable fun a => signedCheck e n (τ a) (M a) (t a) (u a) (v a) (E a) :=
  measurable_defect _ fun J => measurable_score e n J (measurable_coords n hτ hM
    (measurable_lengths n ht hu) hv he)

@[fun_prop] theorem measurable_badWeight (e : Ends) (n : ℕ) (J : Finset ℕ)
    (hτ : Measurable τ) (hM : Measurable M) (ht : Measurable t) (hq : Measurable q)
    (hu : Measurable u) (hv : Measurable v) (he : Measurable E) :
    Measurable fun a => badWeight e n (τ a) (M a) (t a) (q a) J (u a) (v a) (E a) := by
  have hm := measurable_signedCheck e n hτ hM ht hu hv he
  exact Measurable.ite (measurableSet_eq_fun hm (measurable_const (a := (0:ℝ)))).compl
    (by fun_prop) measurable_const

end

end NonlinearEW.Positive
