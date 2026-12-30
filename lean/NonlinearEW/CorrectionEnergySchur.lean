import NonlinearEW.CorrectionEnergyFourth
import NonlinearEW.CorrectionBudget

/-!
# A weighted Schur estimate for the contraction

The hypotheses distinguish the weights needed in the two orientations.
This avoids a global integrability assumption on the jump measure.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open NonlinearEW.Sharp.Correction

theorem contraction_test {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {L : X → X → ℝ} {f w : X → ℝ} {U V T : ℝ}
    (hm : Measurable (uncurry L)) (hf : Measurable f) (hw : Measurable w)
    (hn : ∀ z, 0 ≤ w z) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (ht : Budget μ (fun z => |f z| * w z) T)
    (hr : ∀ z, Budget μ (fun y => |L z y| * |f y|) (U * w z))
    (hc : ∀ y, Budget μ (fun z => |L z y| * w z) (V * w y)) :
    Budget μ (fun z => (∫ y, L z y * f y ∂μ)^2) (U * (V * T)) := by
  let H := fun p : X × X => |L p.1 p.2| * w p.1 * |f p.2|
  have hH : Measurable H :=
    (hm.norm.mul (hw.comp measurable_fst)).mul (hf.norm.comp measurable_snd)
  have hH₀ (p : X × X) : 0 ≤ H p :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (hn _)) (abs_nonneg _)
  have hH₁ (y : X) : (∫ z, H (z,y) ∂μ) ≤ V * (|f y| * w y) := by
    dsimp only [H]
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (hc y).2 (abs_nonneg _)).trans_eq (by ring)
  have hJ := ht.mul hv
  have hcol : Integrable (fun y => ∫ z, H (z,y) ∂μ) μ := by
    refine hJ.1.mono' hH.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => (Real.norm_of_nonneg
      (integral_nonneg fun z => hH₀ (z,y))).trans_le (hH₁ y)
  have hi : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff' hH.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (hc y).1.mul_const |f y|,?_⟩
    simpa only [fun p => Real.norm_of_nonneg (hH₀ p)] using hcol
  have hi' : Budget μ (fun z => ∫ y, H (z,y) ∂μ) (V*T) := by
    refine ⟨hi.integral_prod_left,?_⟩
    rw [← integral_prod H hi,integral_prod_symm H hi]
    exact (integral_mono hcol hJ.1 hH₁).trans hJ.2
  have hR (z : X) :
      (∫ y, L z y * f y ∂μ)^2 ≤ U * ∫ y, H (z,y) ∂μ := by
    have he : |∫ y, L z y * f y ∂μ| ≤ ∫ y, |L z y| * |f y| ∂μ := by
      simp_rw [← abs_mul]
      exact abs_integral_le_integral_abs
    rw [← sq_abs,sq]
    refine (mul_le_mul (he.trans (hr z).2) he (abs_nonneg _) (mul_nonneg hu (hn z))).trans_eq ?_
    rw [mul_assoc,← integral_const_mul]
    exact congrArg (U * ·) (integral_congr_ae (ae_of_all _ fun y => by unfold H; ring))
  have hm' : Measurable (fun z => (∫ y, L z y * f y ∂μ)^2) :=
    ((hm.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable.pow_const _
  have hi'' := hi'.mul hu
  have hin := hi''.1.mono' hm'.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hR z))
  exact ⟨hin,(integral_mono hin hi''.1 hR).trans hi''.2⟩

end NonlinearEW.Sharp.Expansion
