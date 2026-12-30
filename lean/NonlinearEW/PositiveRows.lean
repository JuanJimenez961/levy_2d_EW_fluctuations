import NonlinearEW.PositiveCoordinates

/-!
# Finite product measures and ordered clocks

Rows are indexed by the natural numbers and padded with zeros beyond
the active prefix. In the simplex the largest time occurs first.
-/
open MeasureTheory Set Finset Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

section Rows
variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A]

@[fun_prop] theorem measurable_row_push {a : A → X} {p : A → ℕ → X}
    (ha : Measurable a) (hp : Measurable p) : Measurable (fun x => push (a x) (p x)) := by
  refine Measurable.of_eval fun i => ?_
  cases i with
  | zero => exact ha
  | succ i => exact (measurable_pi_apply i).comp hp

@[fun_prop] theorem measurable_row_rest : Measurable (rest (α := X)) :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

variable [Zero X]

def rowLaw (μ : Measure X) : ℕ → Measure (ℕ → X)
  | 0 => Measure.dirac 0
  | n+1 => (μ.prod (rowLaw μ n)).map (fun z => push z.1 z.2)

instance (μ : Measure X) [SFinite μ] (n : ℕ) : SFinite (rowLaw μ n) := by
  induction n with
  | zero => rw [rowLaw]; infer_instance
  | succ n ih => rw [rowLaw]; infer_instance

variable {μ : Measure X} [SFinite μ]

theorem row_step (n : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw μ (n+1)) = ∫⁻ x, ∫⁻ p, F (push x p) ∂rowLaw μ n ∂μ := by
  have hm : Measurable (fun z : X × (ℕ → X) => push z.1 z.2) := by fun_prop
  rw [rowLaw, lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

theorem row_swap (n : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw μ (n+1)) = ∫⁻ p, ∫⁻ x, F (push x p) ∂μ ∂rowLaw μ n := by
  have hm : Measurable (fun z : X × (ℕ → X) => push z.1 z.2) := by fun_prop
  rw [rowLaw, lintegral_map hF hm]
  exact lintegral_prod_symm _ (hF.comp hm).aemeasurable

theorem row_product (n : ℕ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, ∏ i ∈ range n, f (p i) ∂rowLaw μ n) = (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero => simp [rowLaw]
  | succ n ih =>
    have hm (m : ℕ) : Measurable (fun p : ℕ → X => ∏ i ∈ range m, f (p i)) :=
      Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    rw [row_step n (hm (n+1))]
    simp only [prod_range_succ', show ∀ x p i, @push X x p (i+1) = p i from fun _ _ _ => rfl,
      push_zero]
    simp_rw [lintegral_mul_const _ (hm n), ih, lintegral_const_mul _ hf, pow_succ]

def rowEquiv : X × (ℕ → X) ≃ᵐ (ℕ → X) where
  toFun z := push z.1 z.2
  invFun p := (p 0,rest p)
  left_inv _ := rfl
  right_inv p := by funext i; cases i <;> rfl
  measurable_toFun := measurable_row_push measurable_fst measurable_snd
  measurable_invFun := (measurable_pi_apply 0).prodMk measurable_row_rest

omit [SFinite μ] in
theorem row_ae (n : ℕ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p ∂rowLaw μ n, ∀ i < n, P (p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rowLaw]
    apply (rowEquiv (X := X)).measurableEmbedding.ae_map_iff.mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP,
      Measure.quasiMeasurePreserving_snd.ae ih] with z hz hp
    intro i hi
    cases i with
    | zero => exact hz
    | succ i => exact hp i (Nat.lt_of_succ_lt_succ hi)

end Rows

def descending : ℕ → ℝ → Row → Prop
  | 0, _, _ => True
  | n+1, t, u => u 0 ∈ Ioo 0 t ∧ descending n (u 0) (rest u)

def lengths : ℕ → ℝ → Row → Row
  | 0, t, _ => push t 0
  | n+1, t, u => push (t - u 0) (lengths n (u 0) (rest u))

@[fun_prop] theorem measurable_lengths {A : Type} [MeasurableSpace A]
    (n : ℕ) {t : A → ℝ} {u : A → Row} (ht : Measurable t) (hu : Measurable u) :
    Measurable (fun a => lengths n (t a) (u a)) := by
  induction n generalizing t u with
  | zero => simp only [lengths]; fun_prop
  | succ n ih =>
    simp only [lengths]
    exact measurable_row_push (ht.sub ((measurable_pi_apply 0).comp hu))
      (ih ((measurable_pi_apply 0).comp hu) (measurable_row_rest.comp hu))

theorem lengths_pos {n : ℕ} {t : ℝ} (ht : 0 < t) {u : Row} (hu : descending n t u) :
    ∀ i ≤ n, 0 < lengths n t u i := by
  induction n generalizing t u with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact ht
  | succ n ih =>
    rw [descending] at hu
    intro i hi
    cases i with
    | zero => exact sub_pos.mpr hu.1.2
    | succ i => exact ih hu.1.1 hu.2 i (Nat.le_of_succ_le_succ hi)

theorem span_lengths (n : ℕ) (t : ℝ) (u : Row) : span n (lengths n t u) = t := by
  induction n generalizing t u with
  | zero => rw [span_zero]; rfl
  | succ n ih =>
    rw [span_succ, lengths, push_zero, rest_push, ih, sub_add_cancel]

theorem measurable_descending {A : Type} [MeasurableSpace A]
    (n : ℕ) {t : A → ℝ} {u : A → Row} (ht : Measurable t) (hu : Measurable u) :
    MeasurableSet {x | descending n (t x) (u x)} := by
  induction n generalizing t u with
  | zero => simp [descending]
  | succ n ih =>
    have hm := (measurable_pi_apply 0).comp hu
    exact ((measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter (measurableSet_lt hm ht)).inter
      (ih hm (measurable_row_rest.comp hu))

def times (n : ℕ) (t : ℝ) := (rowLaw volume n).restrict {u | descending n t u}

instance (n : ℕ) (t : ℝ) : SFinite (times n t) := by unfold times; infer_instance

theorem times_ae (n : ℕ) (t : ℝ) : ∀ᵐ u ∂times n t, descending n t u :=
  ae_restrict_mem (measurable_descending n measurable_const measurable_id)

@[simp] theorem times_zero (t : ℝ) : times 0 t = Measure.dirac 0 := by
  simp [times, descending, rowLaw]

theorem times_step (n : ℕ) (t : ℝ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F u ∂times (n+1) t) =
      ∫⁻ s in Ioo 0 t, ∫⁻ u, F (push s u) ∂times n s := by
  classical
  have hm (k : ℕ) (s : ℝ) : MeasurableSet {u | descending k s u} :=
    measurable_descending k measurable_const measurable_id
  rw [times, ← lintegral_indicator (hm _ _), row_step n (hF.indicator (hm _ _)),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases h : s ∈ Ioo 0 t
  · rw [Set.indicator_of_mem h, times, ← lintegral_indicator (hm _ _)]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, mem_ofPred, descending, push_zero, rest_push, h, true_and]
  · simp only [Set.indicator, mem_ofPred, descending, push_zero, h, false_and, ↓reduceIte,
      lintegral_zero]

@[fun_prop] theorem measurable_times {A : Type} [MeasurableSpace A]
    (n : ℕ) {t : A → ℝ} {F : A → Row → ℝ≥0∞}
    (ht : Measurable t) (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => ∫⁻ u, F x u ∂times n (t x) := by
  have hm := hF.indicator (measurable_descending n (ht.comp measurable_fst) measurable_snd)
  have hs (s : ℝ) : MeasurableSet {u | descending n s u} :=
    measurable_descending n measurable_const measurable_id
  simp_rw [times, ← lintegral_indicator (hs _)]
  exact hm.lintegral_prod_right'

end NonlinearEW.Positive
