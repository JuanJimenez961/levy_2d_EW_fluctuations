import NonlinearEW.PositiveDisintegration

/-!
# Spatial integration over chains

All cutoffs and signed factors are independent of locations.
Integrating a chain of transition densities against a harmonic initial
profile removes every spatial variable, with the exact end factor.
-/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

variable {X : Type}

def traceRow (ρ : ℝ → X → X → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) :
    ℕ → ℝ × X → Row → (ℕ → X) → ℝ≥0∞
  | 0,q,_,_ => g q
  | n+1,q,u,w => traceRow ρ g n (u 0,w 0) (rest u) (rest w) * ρ (q.1-u 0) q.2 (w 0)

theorem traces_row (ρ : ℝ → X → X → ℝ≥0∞) (g : ℝ × X → ℝ≥0∞) (n : ℕ)
    (q : ℝ × X) (p : Ordered.Path X) :
    Ordered.traces ρ g n q p = traceRow ρ g n q (clockRow p) (placeRow p) := by
  induction n generalizing q p with
  | zero => rfl
  | succ n ih => rw [Ordered.traces,traceRow,ih]; rfl

section
variable [MeasurableSpace X] {ρ : ℝ → X → X → ℝ≥0∞} {g : ℝ × X → ℝ≥0∞}

theorem measurable_traceRow {A : Type} [MeasurableSpace A]
    (hr : Measurable fun a : ℝ × X × X => ρ a.1 a.2.1 a.2.2) (hg : Measurable g)
    (n : ℕ) {q : A → ℝ × X} {u : A → Row} {w : A → ℕ → X}
    (hq : Measurable q) (hu : Measurable u) (hw : Measurable w) :
    Measurable fun a => traceRow ρ g n (q a) (u a) (w a) := by
  induction n generalizing q u w with
  | zero => exact hg.comp hq
  | succ n ih =>
    have hu₀ := (measurable_pi_apply 0).comp hu
    have hw₀ := (measurable_pi_apply 0).comp hw
    exact (ih (hu₀.prodMk hw₀) (measurable_row_rest.comp hu)
      (measurable_row_rest.comp hw)).mul
      (hr.comp ((hq.fst.sub hu₀).prodMk (hq.snd.prodMk hw₀)))

variable [Zero X] {μ : Measure X} [SFinite μ]

theorem traceRow_mass (hr : IsTransitionDensity ρ μ) (hg : IsHarmonic ρ μ 0 g)
    {n : ℕ} {q : ℝ × X} {u : Row} (hu : descending n q.1 u) :
    (∫⁻ w, traceRow ρ g n q u w ∂rowLaw μ n) = g q := by
  have hm (k : ℕ) (q : ℝ × X) (u : Row) : Measurable (traceRow ρ g k q u) :=
    measurable_traceRow hr.measurable hg.measurable k measurable_const measurable_const measurable_id
  induction n generalizing q u with
  | zero =>
    rw [rowLaw,lintegral_dirac' _ (hm _ _ _)]
    rfl
  | succ n ih =>
    rw [row_step _ (hm _ _ _)]
    refine Eq.trans ?_ (hg.lintegral_eq (u 0) q.1 q.2 hu.1.1 hu.1.2)
    refine lintegral_congr fun x => ?_
    simp only [traceRow,push_zero,rest_push]
    rw [lintegral_mul_const _ (hm _ _ _),ih (q := (u 0,x)) hu.2,mul_comm]

end

theorem band_step (β b L : ℝ) (n : ℕ) (t : ℝ) (p : Ordered.Path X) :
    band β b L (n+1) t p =
      if 0 < (p 0).1 ∧ (p 0).1 < t then
        weight β b L (p 0).2.2 * band β b L n (p 0).1 (rest p) else 0 := by
  have hd : descending (n+1) t (clockRow p) ↔
      (0 < (p 0).1 ∧ (p 0).1 < t) ∧ descending n (p 0).1 (clockRow (rest p)) := Iff.rfl
  by_cases h : 0 < (p 0).1 ∧ (p 0).1 < t
  · by_cases h' : descending n (p 0).1 (clockRow (rest p))
    · rw [band,band,Set.indicator_of_mem (hd.mpr ⟨h,h'⟩),ite_eq_left h,
        Set.indicator_of_mem h',visitWeight,visitWeight,prod_range_succ',mul_comm]
      rfl
    · simp [band,Set.indicator,hd,h,h']
  · simp [band,Set.indicator,hd,h]

variable {d : ℕ}

theorem heatProduct_rows (β b L : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (n : ℕ)
    (q : ℝ × (Fin d → ℝ)) (p : Ordered.Path (Fin d → ℝ)) :
    Ordered.heatProduct (weight β b L) 0 g n q p =
      band β b L n q.1 p * traceRow heat g n q (clockRow p) (placeRow p) := by
  induction n generalizing q p with
  | zero => simp [Ordered.heatProduct,band,descending,visitWeight,traceRow]
  | succ n ih =>
    rw [Ordered.heatProduct,band_step,link,traceRow,ih]
    split
    · rw [show rest (clockRow p) = clockRow (rest p) by rfl,
        show rest (placeRow p) = placeRow (rest p) by rfl]
      simp only [clockRow,placeRow]
      ring
    · simp

theorem heatProduct_mono {b : ℝ} (hb : 0 ≤ b) (β L : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (p : Ordered.Path (Fin d → ℝ)) :
    Ordered.heatProduct (weight β b L) 0 g n q p ≤
      Ordered.heatProduct (weight β 0 L) 0 g n q p := by
  rw [heatProduct_rows,heatProduct_rows]
  exact mul_le_mul' (band_mono hb _ _ _ _ _) le_rfl


theorem ordered_harmonic {Y : Type} [MeasurableSpace Y] [Zero Y]
    {μ : Measure Y} [SFinite μ] {ρ : ℝ → Y → Y → ℝ≥0∞} {g : ℝ × Y → ℝ≥0∞}
    (hr : IsTransitionDensity ρ μ) (hg : IsHarmonic ρ μ 0 g)
    {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β)
    (L : ℝ) (n : ℕ) (q : ℝ × Y)
    {F : Row → Row → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ p, band β 0 L n q.1 p * traceRow ρ g n q (clockRow p) (placeRow p) *
      F (clockRow p) (sizeRow β p)
      ∂Ordered.simplex (volume.prod (μ.prod (levyMeasure α))) n q.1) =
      g q * ∫⁻ u, ∫⁻ v, F u v ∂rowLaw (sizes α (α * β ^ α) (β*L)) n ∂times n q.1 := by
  have hm : Measurable fun a : Row × Row × (ℕ → Y) =>
      traceRow ρ g n q a.1 a.2.2 * F a.1 a.2.1 :=
    (measurable_traceRow hr.measurable hg.measurable n measurable_const
      measurable_fst measurable_snd.snd).mul (hF.comp (measurable_fst.prodMk measurable_snd.fst))
  simp_rw [mul_assoc]
  rw [ordered_rows ha hβ L n q.1 μ (F := fun u v x => traceRow ρ g n q u x * F u v) hm,
    ← lintegral_const_mul _ hF.lintegral_prod_right]
  refine lintegral_congr_ae ?_
  filter_upwards [times_ae n q.1] with u hu
  have hmu : Measurable (F u) := hF.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hmu]
  refine lintegral_congr fun v => ?_
  rw [lintegral_mul_const _ (by
    exact measurable_traceRow hr.measurable hg.measurable n measurable_const measurable_const
      measurable_id),traceRow_mass hr hg (q := q) hu]

theorem heatProduct_integral {g : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hg : IsHarmonic heat volume 0 g)
    {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β)
    (L : ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ))
    {F : Row → Row → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ p, Ordered.heatProduct (weight β 0 L) 0 g n q p * F (clockRow p) (sizeRow β p)
      ∂Ordered.simplex (intensity d α) n q.1) =
      g q * ∫⁻ u, ∫⁻ v, F u v ∂rowLaw (sizes α (α * β ^ α) (β*L)) n ∂times n q.1 := by
  simp_rw [heatProduct_rows]
  exact ordered_harmonic isTransitionDensity_heat hg ha hβ L n q hF

theorem heatProduct_integral_le {g : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hg : IsHarmonic heat volume 0 g)
    {α β b : ℝ} (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b)
    (L : ℝ) (n : ℕ) (q : ℝ × (Fin d → ℝ))
    {F : Row → Row → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ p, Ordered.heatProduct (weight β b L) 0 g n q p * F (clockRow p) (sizeRow β p)
      ∂Ordered.simplex (intensity d α) n q.1) ≤
      g q * ∫⁻ u, ∫⁻ v, F u v ∂rowLaw (sizes α (α * β ^ α) (β*L)) n ∂times n q.1 :=
  (lintegral_mono fun p => mul_le_mul' (heatProduct_mono hb _ _ _ _ _ p) le_rfl).trans
    (le_of_eq (heatProduct_integral hg ha hβ L n q hF))

end NonlinearEW.Positive
