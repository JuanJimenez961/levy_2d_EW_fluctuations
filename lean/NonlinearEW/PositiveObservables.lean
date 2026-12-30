import NonlinearEW.PositiveBlockSeries
import NonlinearEW.PositiveLogRows

/-! # Ordinary and one-endpoint indicators in logarithmic coordinates -/
open MeasureTheory Set Filter Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem row_erase {X : Type} [Zero X] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {n j : ℕ} (h : j ≤ n) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (eraseRow j p) ∂rowLaw μ (n+1)) = ∫⁻ p, F p ∂rowLaw μ n := by
  induction j generalizing n F with
  | zero =>
    rw [row_step _ (by fun_prop)]
    simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      conv_lhs => rw [row_step _ (by fun_prop)]
      conv_rhs => rw [row_step _ hF]
      refine lintegral_congr fun x => ?_
      simp only [eraseRow_succ_push]
      exact ih (Nat.le_of_succ_le_succ h) (F := fun p => F (push x p)) (by fun_prop)

theorem row_paste {X : Type} [Zero X] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (i j : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw μ (i+j)) =
      ∫⁻ p, ∫⁻ q, F (paste i p q) ∂rowLaw μ j ∂rowLaw μ i := by
  induction i generalizing F with
  | zero => simp [rowLaw,paste]
  | succ i ih =>
    have hm {A : Type} [MeasurableSpace A] (k : ℕ)
        {p q : A → ℕ → X} (hp : Measurable p) (hq : Measurable q) :
        Measurable fun a => paste k (p a) (q a) := by
      induction k generalizing p with
      | zero => exact hq
      | succ k ih =>
        exact measurable_row_push ((measurable_pi_apply 0).comp hp)
          (ih (measurable_row_rest.comp hp))
    have h : Measurable fun p => ∫⁻ q, F (paste (i+1) p q) ∂rowLaw μ j :=
      (hF.comp (hm _ measurable_fst measurable_snd)).lintegral_prod_right'
    rw [Nat.succ_add,row_step _ hF,row_step _ h]
    exact lintegral_congr fun x => ih (F := fun p => F (push x p)) (by fun_prop)

theorem path_prefix {n : ℕ} {p q : Path} (h : ∀ i < n, p i = q i) (s : Bits) :
    incoming n p s = incoming n q s ∧ cost n p s = cost n q s := by
  induction n generalizing p q s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hi,hc⟩ := ih (p := rest p) (q := rest q)
      (fun i h' => h (i+1) (Nat.succ_lt_succ h')) (rest s)
    simp only [incoming,cost,h 0 (Nat.succ_pos _),hi,hc,and_self]

theorem startIndicator_congr {n : ℕ} {p q : Path} (h : ∀ i < n, p i = q i) (x : ℝ) :
    startIndicator n x p = startIndicator n x q := by
  have he : ∀ s, cost (n+1) (push (0,x) p) s = cost (n+1) (push (0,x) q) s := by
    intro s
    obtain ⟨hi,hc⟩ := path_prefix h (rest s)
    rw [cost,cost,rest_push,rest_push,push_zero,push_zero,hi,hc]
  have hh : 0 ≤ best n (push (0,x) p) ↔ 0 ≤ best n (push (0,x) q) := by
    simp_rw [le_best_iff,he]
  simp only [startIndicator,hit,hh]

def pointIndicator (n : ℕ) (x y : Row) := startIndicator n 0 (zipRow x y)
def freeIndicator (n : ℕ) (x y : Row) := startIndicator n (y 0) (zipRow x (rest y))

@[fun_prop] theorem measurable_pointIndicator {A : Type} [MeasurableSpace A]
    (n : ℕ) {x y : A → Row} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => pointIndicator n (x a) (y a) := by
  unfold pointIndicator
  fun_prop

@[fun_prop] theorem measurable_freeIndicator {A : Type} [MeasurableSpace A]
    (n : ℕ) {x y : A → Row} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => freeIndicator n (x a) (y a) := by
  unfold freeIndicator
  fun_prop

theorem flag_hit {s : Finset ℕ → ℝ} {J : Finset ℕ} {b : ℝ}
    (h : valid s J ↔ 0 ≤ b) : ENNReal.ofReal (flag s J) = hit 0 b := by
  by_cases hb : 0 ≤ b
  · rw [flag_one (h.mpr hb),hit,ite_eq_left hb,ENNReal.ofReal_one]
  · rw [flag_zero (mt h.mp hb),hit,ite_eq_right hb,ENNReal.ofReal_zero]

theorem point_check {τ : ℝ} (hτ : 0 ≤ τ) (M t : ℝ) (n : ℕ) (u v E : Row) :
    ENNReal.ofReal (checkPath .point n τ M t u v E) =
      pointIndicator n (heightRow τ (eraseRow n (lengths n t u)) (eraseRow n E))
        (verticalRow τ M v) := by
  let p := coords n τ M (lengths n t u) v E
  have hp : above n 0 p := above_prefix (coords_above hτ n M _ _ _) (Nat.le_succ _)
  apply (flag_hit ((score_valid_point hp).trans (admissible_iff n _))).trans
  refine startIndicator_congr ?_ 0
  intro i hi
  simp [p,coords,heightRow,zipRow,verticalRow,hi,eraseRow_apply]

theorem free_check (τ M t : ℝ) (n : ℕ) (u v E : Row) :
    ENNReal.ofReal (checkPath .free (n+1) τ M t u v E) =
      freeIndicator n (heightRow τ (eraseRow n (rest (lengths (n+1) t u))) (eraseRow n (rest E)))
        (verticalRow τ M v) := by
  let p := coords (n+1) τ M (lengths (n+1) t u) v E
  have he (s : Bits) : cost (n+1) p s = cost (n+1) (push (0,vertical τ M (v 0)) (rest p)) s := by
    rw [cost,cost,push_zero,rest_push]
    simp [p,coords]
  have ha : valid (score .free (n+1) p) (range (n+1)) ↔
      0 ≤ best n (push (0,vertical τ M (v 0)) (rest p)) := by
    rw [score_valid_free,admissible,le_best_iff]
    simp_rw [he]
  apply (flag_hit ha).trans
  refine startIndicator_congr ?_ (vertical τ M (v 0))
  intro i hi
  simp [p,coords,heightRow,zipRow,verticalRow,hi,eraseRow_apply,rest]


theorem point_chi {τ : ℝ} (hτ : 0 ≤ τ) (M t : ℝ) (n : ℕ) (u v : Row) :
    ENNReal.ofReal (chi .point n τ M t u v) =
      ∫⁻ E, pointIndicator n (heightRow τ (eraseRow n (lengths n t u)) E)
        (verticalRow τ M v) ∂rowLaw marks n := by
  rw [ofReal_chi]
  simp_rw [point_check hτ]
  exact row_erase (le_refl n) (F := fun E =>
    pointIndicator n (heightRow τ (eraseRow n (lengths n t u)) E)
        (verticalRow τ M v)) (by fun_prop)

theorem free_chi (τ M t : ℝ) (n : ℕ) (u v : Row) :
    ENNReal.ofReal (chi .free (n+1) τ M t u v) =
      ∫⁻ E, freeIndicator n (heightRow τ (eraseRow n (rest (lengths (n+1) t u))) E)
        (verticalRow τ M v) ∂rowLaw marks n := by
  rw [ofReal_chi]
  simp_rw [free_check]
  rw [row_step _ (by fun_prop)]
  simp only [rest_push,lintegral_const,marks_mass,mul_one]
  exact row_erase (le_refl n) (F := fun E =>
    freeIndicator n (heightRow τ (eraseRow n (rest (lengths (n+1) t u))) E)
        (verticalRow τ M v)) (by fun_prop)

theorem pointIndicator_integral (a : ℝ≥0∞) (n : ℕ) :
    (∫⁻ y, ∫⁻ x, pointIndicator n x y ∂rowLaw (heightLaw a) n ∂rowLaw marks n) =
      augmentedFixed a n := by
  rw [augmentedFixed,augmentedMass,withZeros,row_prod_swap _
    (by exact measurable_startIndicator _ measurable_const measurable_id)]
  rfl

theorem freeIndicator_integral (a : ℝ≥0∞) (n : ℕ) :
    (∫⁻ y, ∫⁻ x, freeIndicator n x y ∂rowLaw (heightLaw a) n ∂rowLaw marks (n+1)) =
      augmentedFree a n := by
  rw [row_step _ (by fun_prop),augmentedFree]
  refine lintegral_congr fun z => ?_
  rw [augmentedMass,withZeros,row_prod_swap _
    (by exact measurable_startIndicator _ measurable_const measurable_id)]
  rfl

end NonlinearEW.Positive
