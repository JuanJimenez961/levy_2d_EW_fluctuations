import NonlinearEW.OrderedHeat

/-!
# The heat kernel tested in space

The test may be signed. Measurability follows before any integrability
assumptions, using the total Bochner integral.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]

/-- Test a deterministic heat chaos kernel against the terminal location. -/
def spatialKernel (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (t : ℝ) (h : (Fin d → ℝ) → ℝ) (p : Path (Fin d → ℝ)) : ℝ :=
  ∫ x, h x * heatKernel w s g n (t,x) p

theorem measurable_spatialKernel (hw : Measurable w) (hg : Measurable g) (s : ℝ)
    (n : ℕ) (t : ℝ) {h : (Fin d → ℝ) → ℝ} (hh : Measurable h) :
    Measurable (spatialKernel w s g n t h) := by
  have hm : Measurable (fun u : Path (Fin d → ℝ) × (Fin d → ℝ) =>
      h u.2 * heatKernel w s g n (t,u.2) u.1) :=
    (hh.comp measurable_snd).mul ((measurable_heatKernel hw hg s n).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem spatialKernel_le (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (n : ℕ) (t : ℝ) (h : (Fin d → ℝ) → ℝ) (p : Path (Fin d → ℝ)) :
    ‖spatialKernel w s g n t h p‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ * heatProduct w s g n (t,x) p := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono ?_)
  intro x
  dsimp only
  rw [eNorm_mul,heatKernel,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

end NonlinearEW.Ordered
