import NonlinearEW.PositiveAtoms

/-!
# Disintegration of the ordered intensity

The product of physical sizes is absorbed into `sizes`. The ordered
times, physical sizes and locations then have the three independent
row laws on the right of `ordered_rows`.
-/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

section
variable {X : Type} [MeasurableSpace X] [Zero X]

theorem raw_row (μ : Measure (Atom X)) (n : ℕ) : Ordered.raw μ n = rowLaw μ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ordered.raw,rowLaw,ih]

omit [MeasurableSpace X] [Zero X] in
theorem descending_before {n : ℕ} {t : ℝ} {p : Ordered.Path X}
    (h : descending n t (clockRow p)) : Ordered.before n t p := by
  induction n generalizing t p with
  | zero => trivial
  | succ n ih => exact ⟨h.1.2,ih (p := rest p) h.2⟩

def visitWeight (β b L : ℝ) (n : ℕ) (p : Ordered.Path X) :=
  ∏ i ∈ range n, weight β b L (p i).2.2

def band (β b L : ℝ) (n : ℕ) (t : ℝ) : Ordered.Path X → ℝ≥0∞ :=
  {p | descending n t (clockRow p)}.indicator (visitWeight β b L n)

omit [Zero X] in
@[fun_prop] theorem measurable_visitWeight (β b L : ℝ) (n : ℕ) :
    Measurable (visitWeight (X := X) β b L n) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_weight β b L).comp
    (measurable_pi_apply i).snd.snd

omit [Zero X] in
@[fun_prop] theorem measurable_band (β b L : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (band (X := X) β b L n t) :=
  (measurable_visitWeight β b L n).indicator
    (measurable_descending n measurable_const measurable_clockRow)

omit [MeasurableSpace X] [Zero X] in
theorem band_mono {b : ℝ} (hb : 0 ≤ b) (β L : ℝ) (n : ℕ) (t : ℝ)
    (p : Ordered.Path X) : band β b L n t p ≤ band β 0 L n t p := by
  unfold band
  by_cases h : descending n t (clockRow p)
  · simp only [Set.indicator,mem_ofPred,h,↓reduceIte]
    exact prod_le_prod fun _ _ => weight_mono_lower hb _ _ _
  · simp [Set.indicator,h]

theorem band_simplex (μ : Measure (Atom X)) (β b L : ℝ) (n : ℕ) (t : ℝ)
    (F : Ordered.Path X → ℝ≥0∞) :
    (∫⁻ p, band β b L n t p * F p ∂Ordered.simplex μ n t) =
      ∫⁻ p, band β b L n t p * F p ∂rowLaw μ n := by
  rw [Ordered.simplex,raw_row,← lintegral_indicator (Ordered.measurable_before _ _)]
  refine lintegral_congr fun p => ?_
  by_cases h : Ordered.before n t p
  · exact Set.indicator_of_mem h _
  · have hd : ¬descending n t (clockRow p) := mt descending_before h
    simp [Set.indicator,band,h,hd]

theorem ordered_times {ν : Measure (X × ℝ)} [SFinite ν] (β b L : ℝ) (n : ℕ) (t : ℝ)
    {F : Ordered.Path X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, band β b L n t p * F p ∂Ordered.simplex (volume.prod ν) n t) =
      ∫⁻ u, ∫⁻ q, visitWeight β b L n (zipRow u q) * F (zipRow u q)
        ∂rowLaw ν n ∂times n t := by
  rw [band_simplex,row_prod _ (by fun_prop),times,
    ← lintegral_indicator (show MeasurableSet {u | descending n t u} from
      measurable_descending n measurable_const measurable_id)]
  refine lintegral_congr fun u => ?_
  have he (q : ℕ → X × ℝ) : clockRow (zipRow u q) = u := rfl
  by_cases h : descending n t u <;> simp [band,Set.indicator,he,h]

theorem ordered_rows {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β)
    (L : ℝ) (n : ℕ) (t : ℝ) (μ : Measure X) [SFinite μ]
    {F : Row → Row → (ℕ → X) → ℝ≥0∞}
    (hF : Measurable fun a : Row × Row × (ℕ → X) => F a.1 a.2.1 a.2.2) :
    (∫⁻ p, band β 0 L n t p * F (clockRow p) (sizeRow β p) (placeRow p)
      ∂Ordered.simplex (volume.prod (μ.prod (levyMeasure α))) n t) =
      ∫⁻ u, ∫⁻ v, ∫⁻ x, F u v x ∂rowLaw μ n
        ∂rowLaw (sizes α (α * β ^ α) (β*L)) n ∂times n t := by
  have hm {A : Type} [MeasurableSpace A] {u v : A → Row} {x : A → ℕ → X}
      (hu : Measurable u) (hv : Measurable v) (hx : Measurable x) :
      Measurable (fun a => F (u a) (v a) (x a)) := hF.comp (hu.prodMk (hv.prodMk hx))
  rw [ordered_times β 0 L n t (by exact hm (by fun_prop) (by fun_prop) (by fun_prop))]
  refine lintegral_congr fun u => ?_
  rw [row_prod_swap _ (by
    apply Measurable.mul (by fun_prop)
    exact hm (by fun_prop) (by fun_prop) (by fun_prop))]
  have hg : Measurable fun v => ∫⁻ x, F u v x ∂rowLaw μ n :=
    (hm (measurable_const (a := u)) measurable_fst measurable_snd).lintegral_prod_right'
  rw [← sizes_dilation_row ha hβ L n hg]
  refine lintegral_congr fun z => ?_
  exact lintegral_const_mul (∏ i ∈ range n, weight β 0 L (z i))
    (μ := rowLaw μ n) (f := F u (fun i => β*z i)) (by
      exact hm (measurable_const (a := u)) (measurable_const (a := fun i => β*z i)) measurable_id)

end
end NonlinearEW.Positive
