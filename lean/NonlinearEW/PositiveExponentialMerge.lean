import NonlinearEW.PositiveProjection

/-!
# Auxiliary exponential minima commute with deletion

If the lengths of two gaps are `a` and `b`, then `(a+b) min(E/a,F/b)`
is again a unit exponential. This proves consistency of the auxiliary
law without constructing an auxiliary planar point process.
-/
open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

instance rowLaw_probability {X : Type} [MeasurableSpace X] [Zero X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (rowLaw μ n) := by
  induction n with
  | zero => rw [rowLaw]; infer_instance
  | succ n ih =>
    rw [rowLaw]
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

theorem marks_nonpos {a : ℝ} (ha : a ≤ 0) : marks (Ici a) = 1 := by
  have he : Ici a =ᵐ[marks] univ := by
    filter_upwards [marks_ae] with e he
    exact iff_true_intro (ha.trans he.le : e ∈ Ici a)
  rw [measure_congr he,marks_mass]

def mergeMark (a b x y : ℝ) := min (x/a) (y/b) * (a+b)

@[fun_prop] theorem measurable_mergeMark {X : Type} [MeasurableSpace X] {a b x y : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun t => mergeMark (a t) (b t) (x t) (y t) := by
  unfold mergeMark
  fun_prop

theorem mergeMark_law {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (marks.prod marks).map (fun z => mergeMark a b z.1 z.2) = marks := by
  apply Measure.ext_of_Ici
  intro r
  have ht := add_pos ha hb
  have he : (fun z : ℝ × ℝ => mergeMark a b z.1 z.2) ⁻¹' (Ici r) =
      (Ici (r/(a+b)*a)) ×ˢ (Ici (r/(a+b)*b)) := by
    ext z
    simp only [mem_preimage,mem_Ici,mem_prod,mergeMark,← div_le_iff₀ ht,le_min_iff,
      le_div_iff₀ ha, le_div_iff₀ hb]
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici,he,Measure.prod_prod]
  rcases le_total 0 r with h | h
  · rw [marks_tail (by positivity),marks_tail (by positivity),marks_tail h,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    field_simp
    ring
  · have h' := div_nonpos_of_nonpos_of_nonneg h ht.le
    rw [marks_nonpos (mul_nonpos_of_nonpos_of_nonneg h' ha.le),
      marks_nonpos (mul_nonpos_of_nonpos_of_nonneg h' hb.le),marks_nonpos h,one_mul]

theorem mergeMark_lintegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (mergeMark a b x y) ∂marks ∂marks) = ∫⁻ z, f z ∂marks := by
  conv_rhs => rw [← mergeMark_law ha hb, lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]

def mergeRow (δ E : Row) : Row :=
  push (mergeMark (δ 0) (δ 1) (E 0) (E 1)) (rest (rest E))

@[fun_prop] theorem measurable_mergeRow {X : Type} [MeasurableSpace X] {δ E : X → Row}
    (hd : Measurable δ) (he : Measurable E) : Measurable fun x => mergeRow (δ x) (E x) := by
  unfold mergeRow
  fun_prop

theorem mergeRow_lintegral {δ : Row} (ha : 0 < δ 0) (hb : 0 < δ 1)
    (n : ℕ) {f : Row → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ E, f (mergeRow δ E) ∂rowLaw marks (n+2)) =
      ∫⁻ E, f E ∂rowLaw marks (n+1) := by
  have hm : Measurable fun z : ℝ × Row => f (push z.1 z.2) := by fun_prop
  rw [row_step _ (by fun_prop),row_step _ hf]
  apply Eq.trans _ (mergeMark_lintegral ha hb (hm.lintegral_prod_right' (ν := rowLaw marks n)))
  refine lintegral_congr fun x => ?_
  rw [row_step _ (by fun_prop)]
  rfl

theorem height_merge {τ a b x y : ℝ} (hτ : 0 ≤ τ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    height τ (a+b) (mergeMark a b x y) = min (height τ a x) (height τ b y) := by
  unfold height mergeMark
  rw [mul_div_cancel_right₀ _ (add_pos ha hb).ne',← mul_min_of_nonneg _ _ hτ]
  rcases le_total (x/a) (y/b) with h | h
  · rw [min_eq_left h, min_eq_left (max_le_max le_rfl (log_le_log (div_pos hx ha) h))]
  · rw [min_eq_right h, min_eq_right (max_le_max le_rfl (log_le_log (div_pos hy hb) h))]

theorem coords_step (n : ℕ) (τ M : ℝ) (δ v E : Row) :
    coords (n+1) τ M δ v E = push (height τ (δ 0) (E 0), vertical τ M (v 0))
      (coords n τ M (rest δ) (rest v) (rest E)) := by
  funext i
  cases i <;> simp [coords,push,rest]

theorem coords_merge {τ : ℝ} (hτ : 0 ≤ τ) {δ E : Row} (ha : 0 < δ 0) (hb : 0 < δ 1)
    (hx : 0 < E 0) (hy : 0 < E 1) (n : ℕ) (M : ℝ) (v : Row) :
    mergePath (coords (n+1) τ M δ v E) =
      coords n τ M (addFirst δ) (rest v) (mergeRow δ E) := by
  funext i
  cases i with
  | zero => simp [mergePath,coords,addFirst,rest,mergeRow,height_merge hτ ha hb hx hy]
  | succ i => simp [mergePath,coords,addFirst,rest,mergeRow,push]

end NonlinearEW.Positive
