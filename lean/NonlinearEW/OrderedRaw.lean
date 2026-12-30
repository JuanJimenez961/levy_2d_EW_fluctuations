import NonlinearEW.OrderedLatest

/-!
# Integration of supported kernels on the full product

Both the heat section and the mixed response vanish off decreasing
rows. The unrestricted product is convenient for the second Fubini
step in the mixed moment recursion.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

section
variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}
  {s t : ℝ} {n : ℕ}

omit [MeasurableSpace X] [Zero X] in
lemma between_before {p : Path X} (h : between s n t p) : before n t p := by
  induction n generalizing t p with
  | zero => trivial
  | succ n ih => exact ⟨h.1.2,ih h.2⟩

lemma lintegral_raw_eq {f : Path X → ℝ≥0∞} (h : ∀ p, ¬between s n t p → f p = 0) :
    (∫⁻ p, f p ∂raw μ n) = ∫⁻ p, f p ∂simplex μ n t := by
  rw [simplex,← lintegral_indicator (measurable_before n t)]
  apply lintegral_congr
  intro p
  by_cases hp : before n t p
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp,h p (mt between_before hp)]

lemma integral_raw_eq {f : Path X → ℝ} (h : ∀ p, ¬between s n t p → f p = 0) :
    (∫ p, f p ∂raw μ n) = ∫ p, f p ∂simplex μ n t :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
    h p (mt between_before hp)).symm

lemma integral_raw_step [SFinite μ] {f : Path X → ℝ}
    (hi : Integrable f (raw μ (n+1))) :
    (∫ p, f p ∂raw μ (n+1)) = ∫ z, ∫ p, f (push z p) ∂raw μ n ∂μ := by
  have hm := measurable_push (X:=X) (A:=Atom X × Path X) measurable_fst measurable_snd
  rw [raw] at hi ⊢
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mp hi)

end

variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}

lemma HeatData.raw_heat_mass (h : HeatData α w s g c) (n : ℕ) (q : ℝ × (Fin d → ℝ)) :
    (∫⁻ p, heatProduct w s g n q p ∂raw (intensity d α) n) =
      timeMass s c n q.1 * g q :=
  (lintegral_raw_eq (fun _ hp => heatProduct_off q hp)).trans
    (heat_mass h.meas h.harmonic h.mass n q)

lemma HeatData.integrable_raw (h : HeatData α w s g c) {f : Path (Fin d → ℝ) → ℝ}
    {C : ℝ≥0∞} (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1)
    (hf : Measurable f) (hC : C ≠ ∞) (hb : ∀ p, ‖f p‖ₑ ≤ C * heatProduct w s g n q p) :
    Integrable f (raw (intensity d α) n) := by
  refine ⟨hf.aestronglyMeasurable,(lintegral_mono hb).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ hC,h.raw_heat_mass]
  exact (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (timeMass_finite _ _ _ _) (h.finite _ hq))).lt_top

lemma HeatData.integrable_link (h : HeatData α w s g c)
    {K : Atom (Fin d → ℝ) × Path (Fin d → ℝ) → ℝ} {C : ℝ≥0∞}
    (n : ℕ) (q : ℝ × (Fin d → ℝ)) (hq : s ≤ q.1)
    (hf : Measurable K) (hC : C ≠ ∞)
    (hb : ∀ z p, s < z.1 → ‖K (z,p)‖ₑ ≤ C * heatProduct w s g n (z.1,z.2.1) p) :
    Integrable (fun u => (link heat w s q u.1).toReal * K u)
      ((intensity d α).prod (raw (intensity d α) n)) := by
  have hm := (((measurable_link _ _ s measurable_heat h.meas).comp
    (measurable_const (a:=q) |>.prodMk measurable_fst)).ennreal_toReal).mul hf
  have he : Measurable (heatProduct w s g (n+1) q) :=
    (measurable_heatProduct h.meas h.harmonic.measurable s (n+1)).comp
      (measurable_const.prodMk measurable_id)
  have hdom (u : Atom (Fin d → ℝ) × Path (Fin d → ℝ)) :
      ‖(link heat w s q u.1).toReal * K u‖ₑ ≤ C * heatProduct w s g (n+1) q (push u.1 u.2) := by
    by_cases hz : s < u.1.1
    · simp only [eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,heatProduct,
        NonlinearEW.Positive.push_zero,NonlinearEW.Positive.rest_push]
      rw [mul_left_comm C]
      exact mul_le_mul' ENNReal.ofReal_toReal_le (hb u.1 u.2 hz)
    · simp [link,hz]
  refine ⟨hm.aestronglyMeasurable,(lintegral_mono hdom).trans_lt ?_⟩
  rw [lintegral_const_mul' _ _ hC,← lintegral_map he
    (measurable_push measurable_fst measurable_snd),← raw,h.raw_heat_mass]
  exact (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (timeMass_finite _ _ _ _) (h.finite _ hq))).lt_top

end NonlinearEW.Ordered
