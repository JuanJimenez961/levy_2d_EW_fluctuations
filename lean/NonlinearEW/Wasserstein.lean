import NonlinearEW.LowerBound
import StablePAM.Comparison.WassersteinQuantile
/-!
# Lower bounds in the Wasserstein convention of StablePAM

Both inequalities refer to the infimum over probability laws with the
specified marginals. The perturbation lemma permits nonlinear observables.
-/
open MeasureTheory ProbabilityTheory Filter StablePAM Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace NonlinearEW

theorem gaussian_int (v : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
  exact (memLp_id_gaussianReal 1).integrable (by simp)

/-- A quantitative lower bound with an error in the characteristic function. -/
theorem perturbed_wasserstein_lower {d : ℕ} (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2)
    (v : ℝ≥0) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hi : Integrable (fun x => x) μ)
    {η : ℝ} (hη : 0 ≤ η)
    (hCF : ∀ u, ‖signedCF B α u - charFun μ u‖ ≤ |u| * η) :
    ENNReal.ofReal (gaussianGap v * (2-α) - η) ≤ wassersteinOne μ (gaussianReal 0 v) := by
  apply le_iInf
  rintro ⟨π,h₁,h₂⟩
  change ENNReal.ofReal _ ≤ ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1-z.2| ∂π
  have : IsProbabilityMeasure (π.map Prod.fst) := by rw [h₁]; infer_instance
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have hfst : Integrable Prod.fst π := by
    rw [← h₁] at hi
    exact (integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp hi
  have hsnd : Integrable Prod.snd π := by
    have hj := gaussian_int v
    rw [← h₂] at hj
    exact (integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mp hj
  have hcost : Integrable (fun z : ℝ × ℝ => |z.1-z.2|) π := (hfst.sub hsnd).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hcost (ae_of_all _ fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [sub_le_iff_le_add]
  apply frequency_lower_bound B ha hb v
  · exact add_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hη
  intro u
  have hc := characteristic_distance measurable_fst measurable_snd (hfst.sub hsnd) u
  rw [h₁,h₂] at hc
  rw [mul_add,add_comm]
  rw [← sub_add_sub_cancel (signedCF B α u) (charFun μ u) (charFun (gaussianReal 0 v) u)]
  exact (norm_add_le _ _).trans (add_le_add (hCF u) hc)

/-- Every version of the signed cutoff integral has the same lower bound. -/
theorem integral_wasserstein_lower {d : ℕ} (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2)
    (v : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
    (hn : SatisfiesMecke N P (intensity d α)) {X : Ω → ℝ}
    (hX : IsIntegral B α N P X) :
    ENNReal.ofReal (gaussianGap v * (2-α)) ≤
      wassersteinOne (P.map X) (gaussianReal 0 v) := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.meas.aemeasurable).mpr inferInstance
  have hi : Integrable (fun x => x) (P.map X) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.meas.aemeasurable).mpr hX.int
  obtain ⟨Y,hy,hcf⟩ := exists_integral B hn ha hb
  have hx : ∀ u, ‖signedCF B α u - charFun (P.map X) u‖ ≤ |u| * 0 := by
    intro u
    rw [Measure.map_congr (hX.ae_unique hy), hcf]
    simp
  simpa only [sub_zero] using perturbed_wasserstein_lower B ha hb v hi le_rfl hx

def jointGap (v : ℝ≥0) (c C : ℝ) := gaussianGap v * c / (c+C+gaussianGap v)

theorem jointGap_pos {v : ℝ≥0} (hv : 0 < v) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    0 < jointGap v c C := by
  have := gaussianGap_pos hv
  unfold jointGap
  positivity

/-- The separate lower bounds on the bias and on the stable-to-Gaussian
approximation cannot cancel. The conclusion uses the sum of both scales. -/
theorem bias_noise_lower {d : ℕ} (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2)
    {v : ℝ≥0} (hv : 0 < v) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x) μ) {c C b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hbias : 0 ≤ b)
    (hm : c*b ≤ |∫ x, x ∂μ|)
    (hCF : ∀ u, ‖signedCF B α u - charFun μ u‖ ≤ |u| * (C*b)) :
    ENNReal.ofReal (jointGap v c C * (2-α+b)) ≤ wassersteinOne μ (gaussianReal 0 v) := by
  have h₁ := perturbed_wasserstein_lower B ha hb v hi (mul_nonneg hC hbias) hCF
  have h₂ := lipschitz_integral_le_wassersteinOne (show LipschitzWith 1 (fun x : ℝ => x) from (LipschitzWith.of_dist_le_mul (by intros; simp))) hi (gaussian_int v)
  simp only [integral_id_gaussianReal, sub_zero] at h₂
  let x := max (gaussianGap v * (2-α)-C*b) (c*b)
  have hx : ENNReal.ofReal x ≤ wassersteinOne μ (gaussianReal 0 v) := by
    unfold x
    rcases le_total (gaussianGap v*(2-α)-C*b) (c*b) with hl|hl
    · rw [max_eq_right hl]
      exact (ENNReal.ofReal_le_ofReal hm).trans h₂
    rw [max_eq_left hl]
    exact h₁
  have hp := gaussianGap_pos hv
  apply le_trans _ hx
  apply ENNReal.ofReal_le_ofReal
  unfold jointGap
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hleft : gaussianGap v * (2-α)-C*b ≤ x := le_max_left _ _
  have hright : c*b ≤ x := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left hleft hc.le,
    mul_le_mul_of_nonneg_left hright (add_nonneg hC hp.le)]

end NonlinearEW
