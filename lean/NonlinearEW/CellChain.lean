import NonlinearEW.CellHeat

/-!
# Finite positive polynomials for the iterated heat equation
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open scoped Classical

abbrev Field := Config → Base → ℝ≥0∞

inductive Simple (w : ℝ → ℝ≥0∞) : Field → Prop where
  | term (A : Set Base) (ha : MeasurableSet A) (e : Expr) :
      Simple w (fun m q => if q ∈ A then e.eval w m else 0)
  | plus {f g : Field} (hf : Simple w f) (hg : Simple w g) :
      Simple w (fun m q => f m q + g m q)

def applyKernel (w : ℝ → ℝ≥0∞) (K : Base → Base → ℝ≥0∞) (f : Field) (m : Config) (q : Base) :=
  ∫⁻ z, K q (loc z) * w z.2.2 * f m (loc z) ∂m

namespace Simple
variable {w : ℝ → ℝ≥0∞} {K : Base → Base → ℝ≥0∞} {f : Field}

lemma one (w : ℝ → ℝ≥0∞) : Simple w (fun _ _ => 1) := by
  simpa [Expr.eval] using term (w:=w) univ MeasurableSet.univ (.const 1 ENNReal.one_ne_top)

lemma zero (w : ℝ → ℝ≥0∞) : Simple w (fun _ _ => 0) := by
  simpa [Expr.eval] using term (w:=w) univ MeasurableSet.univ (.const 0 ENNReal.zero_ne_top)

lemma meas (hf : Simple w f) (m : Config) : Measurable (f m) := by
  induction hf with
  | term _ ha _ => exact Measurable.ite ha measurable_const measurable_const
  | plus _ _ ih ig => exact ih.add ig

lemma integrate (hf : Simple w f) (hw : Measurable w)
    {B : Set Base} (hb : MeasurableSet B) (hB : volume B ≠ ∞) :
    ∃ e : Expr, ∀ m : Config,
      (∫⁻ z in zone B, w z.2.2 * f m (loc z) ∂m) = e.eval w m := by
  induction hf with
  | term A ha e =>
    refine ⟨.times (.cell (B ∩ A) (hb.inter ha) (ne_top_of_le_ne_top hB
      (measure_mono inter_subset_left))) e, fun m => ?_⟩
    simp only [Expr.eval]
    rw [raw, ← lintegral_indicator (zone_meas hb),
      ← lintegral_indicator (zone_meas (hb.inter ha)),
      ← lintegral_mul_const _ (show Measurable ((zone (B ∩ A)).indicator (fun p => w p.2.2)) from
        (hw.comp measurable_snd.snd).indicator (zone_meas (hb.inter ha)))]
    apply lintegral_congr
    intro z
    by_cases h : loc z ∈ B <;> by_cases h' : loc z ∈ A <;> simp [zone,h,h']
  | @plus f g hf hg ih ig =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨e',he'⟩ := ig
    refine ⟨.plus e e', fun m => ?_⟩
    simp only [Expr.eval]
    rw [← he, ← he']
    simp_rw [mul_add]
    exact lintegral_add_left ((hw.comp measurable_snd.snd).mul ((hf.meas m).comp loc_meas)) _

lemma apply (hf : Simple w f) (hw : Measurable w) (hk : StepKernel K) :
    Simple w (applyKernel w K f) := by
  induction hk with
  | zero => unfold applyKernel; simpa using zero w
  | rect A B c ha hb hB hc =>
    obtain ⟨e,he⟩ := hf.integrate hw hb hB
    have h : applyKernel w (rectangle A B c) f =
        fun m q => if q ∈ A then Expr.eval w (.times (.const c hc) e) m else 0 := by
      ext m q
      by_cases hq : q ∈ A
      · simp only [applyKernel, ite_eq_left hq, Expr.eval]
        rw [← he,
          ← lintegral_const_mul' _ _ hc, ← lintegral_indicator (zone_meas hb)]
        refine lintegral_congr fun z => ?_
        by_cases hz : loc z ∈ B <;> simp [rectangle,hq,hz,zone,mul_assoc]
      · simp [applyKernel,rectangle,hq]
    rw [h]
    apply term A ha
  | @plus g k hg _ ih ig =>
    have h : applyKernel w (fun q p => g q p + k q p) f =
        fun m q => applyKernel w g f m q + applyKernel w k f m q := by
      ext m q
      unfold applyKernel
      simp_rw [add_mul]
      have h1 : Measurable (fun z : Point => g q (loc z)) :=
        hg.meas.comp (measurable_const.prodMk loc_meas)
      exact lintegral_add_left ((h1.mul (hw.comp measurable_snd.snd)).mul
        ((hf.meas m).comp loc_meas)) _
    rw [h]
    exact ih.plus ig

/-- The endpoint integration only uses a nonnegative integrable test. -/
lemma tested (hf : Simple w f) {u : (Fin 2 → ℝ) → ℝ≥0∞} (hu : Measurable u)
    (hi : (∫⁻ x, u x) ≠ ∞) (t : ℝ) :
    ∃ e : Expr, ∀ m : Config, (∫⁻ x, u x * f m (t,x)) = e.eval w m := by
  induction hf with
  | term A ha e =>
    let B := {x | (t,x) ∈ A}
    have hb : MeasurableSet B := (measurable_const.prodMk measurable_id) ha
    refine ⟨.times (.const (∫⁻ x in B, u x) (ne_top_of_le_ne_top hi
      (setLIntegral_le_lintegral _ _))) e, fun m => ?_⟩
    simp only [Expr.eval]
    rw [← lintegral_indicator hb,
      ← lintegral_mul_const _ (hu.indicator hb)]
    apply lintegral_congr
    intro x
    by_cases h : (t,x) ∈ A <;> simp [B,h]
  | @plus f g hf _ ih ig =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨e',he'⟩ := ig
    refine ⟨.plus e e', fun m => ?_⟩
    simp only [Expr.eval]
    rw [← he, ← he']
    simp_rw [mul_add]
    exact lintegral_add_left (hu.mul ((hf.meas m).comp (measurable_const.prodMk measurable_id))) _

end Simple

def iterate (w : ℝ → ℝ≥0∞) : ℕ → Field
  | 0 => fun _ _ => 1
  | k+1 => fun m q => 1 + applyKernel w (kernel k) (iterate w k) m q

theorem iterate_simple {w : ℝ → ℝ≥0∞} (hw : Measurable w) (k : ℕ) : Simple w (iterate w k) := by
  induction k with
  | zero => exact Simple.one _
  | succ k ih => exact (Simple.one _).plus (ih.apply hw (kernel_step k))

end NonlinearEW.Cells
