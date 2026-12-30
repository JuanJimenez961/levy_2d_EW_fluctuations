import NonlinearEW.PositiveConsistency

/-!
# Factoring a row of product measures

Independent time, size and spatial coordinates can be integrated by
rows, keeping the time simplex on the outside.
-/
open MeasureTheory Function Set Filter Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

section
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]

def zipRow (u : ℕ → X) (v : ℕ → Y) := fun i => (u i,v i)

@[fun_prop] theorem measurable_zipRow {u : A → ℕ → X} {v : A → ℕ → Y}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun a => zipRow (u a) (v a) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp hu).prodMk ((measurable_pi_apply i).comp hv)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem zip_push (x : X) (y : Y) (u : ℕ → X) (v : ℕ → Y) :
    zipRow (push x u) (push y v) = push (x,y) (zipRow u v) := by
  funext i
  cases i <;> rfl

variable [Zero X] [Zero Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem row_prod (n : ℕ) {F : (ℕ → X × Y) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw (μ.prod ν) n) =
      ∫⁻ u, ∫⁻ v, F (zipRow u v) ∂rowLaw ν n ∂rowLaw μ n := by
  induction n generalizing F with
  | zero =>
    simp only [rowLaw,lintegral_dirac' _ hF,lintegral_dirac' _ (show Measurable
      (fun u => ∫⁻ v, F (zipRow u v) ∂Measure.dirac (0:ℕ → Y)) by fun_prop)]
    rw [lintegral_dirac' _ (by fun_prop)]
    rfl
  | succ n ih =>
    have hm : Measurable fun z : (X × Y) × (ℕ → X × Y) => F (push z.1 z.2) := by fun_prop
    conv_lhs =>
      rw [row_step _ hF, lintegral_prod _
        (hm.lintegral_prod_right' (ν := rowLaw (μ.prod ν) n)).aemeasurable]
    conv_rhs => rw [row_step _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    calc
      _ = ∫⁻ y, ∫⁻ u, ∫⁻ v, F (push (x,y) (zipRow u v)) ∂rowLaw ν n
          ∂rowLaw μ n ∂ν := by
        exact lintegral_congr fun y => ih (by fun_prop)
      _ = _ := by
        rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop)]
        refine lintegral_congr fun u => ?_
        rw [row_step _ (by fun_prop)]
        simp only [zip_push]

theorem row_prod_swap (n : ℕ) {F : (ℕ → X × Y) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw (μ.prod ν) n) =
      ∫⁻ v, ∫⁻ u, F (zipRow u v) ∂rowLaw μ n ∂rowLaw ν n := by
  rw [row_prod _ hF,lintegral_lintegral_swap
    (by apply Measurable.aemeasurable; unfold uncurry; fun_prop)]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem subrow_map {f : X → Y} (hf : f 0 = 0) (n : ℕ) (u : ℕ → X) (s : Bits) :
    (fun i => f (subrow n u s i)) = subrow n (fun i => f (u i)) s := by
  induction n generalizing u s with
  | zero => simp [subrow,hf]; rfl
  | succ n ih =>
    simp only [subrow]
    split
    · funext i
      cases i with
      | zero => rfl
      | succ i => exact congrFun (ih (rest u) (rest s)) i
    · exact ih (rest u) (rest s)

theorem row_weight_map {w : X → ℝ≥0∞} {f : X → Y}
    (hw : Measurable w) (hf : Measurable f) (hz : f 0 = 0)
    (h : ∀ g : Y → ℝ≥0∞, Measurable g → (∫⁻ x, w x * g (f x) ∂μ) = ∫⁻ y, g y ∂ν)
    (n : ℕ) {F : (ℕ → Y) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, (∏ i ∈ range n, w (p i)) * F (fun i => f (p i)) ∂rowLaw μ n) =
      ∫⁻ q, F q ∂rowLaw ν n := by
  have hm (k : ℕ) : Measurable (fun p : ℕ → X => ∏ i ∈ range k, w (p i)) :=
    Finset.measurable_fun_prod _ fun i _ => hw.comp (measurable_pi_apply i)
  induction n generalizing F with
  | zero =>
    simp only [rowLaw,range_zero]
    rw [lintegral_dirac' _ (by fun_prop),lintegral_dirac' _ hF]
    simp [hz]; rfl
  | succ n ih =>
    have hpush (x : X) (p : ℕ → X) :
        (fun i => f (push x p i)) = push (f x) (fun i => f (p i)) := by
      funext i; cases i <;> rfl
    rw [row_step _ (by fun_prop),row_step _ hF,← h _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [prod_range_succ',push_zero,show ∀ p i, push x p (i+1) = p i from fun _ _ => rfl,
      hpush]
    simp_rw [mul_right_comm _ (w x), mul_comm _ (w x)]
    rw [lintegral_const_mul _ (by fun_prop),ih (F := fun q => F (push (f x) q)) (by fun_prop)]

end
end NonlinearEW.Positive
