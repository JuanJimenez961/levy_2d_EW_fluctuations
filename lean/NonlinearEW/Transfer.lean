import NonlinearEW.HeatKernelLimit
import NonlinearEW.Scales

/-!
# Passing quantitative errors to the limiting law

The noise spaces may change with n. All nonlinear estimates below are explicit
hypotheses. No stochastic estimate is postulated as an axiom.
-/
open MeasureTheory ProbabilityTheory StablePAM Filter Set
open scoped Topology NNReal
noncomputable section
namespace NonlinearEW

theorem phase_lipschitz (u x y : ℝ) :
    ‖charWave u x - charWave u y‖ ≤ |u| * |x-y| := by
  have h : LipschitzWith 1 (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    · exact fun v => ((((hasDerivAt_id (v:ℂ)).comp_ofReal).mul_const Complex.I).cexp).differentiableAt
    · intro v
      have hd : HasDerivAt (fun a : ℝ => Complex.exp ((a:ℂ)*Complex.I))
          (Complex.exp ((v:ℂ)*Complex.I)*Complex.I) v := by
        simpa using! (((hasDerivAt_id (v:ℂ)).mul_const Complex.I).cexp).comp_ofReal
      rw [hd.deriv]
      change ‖Complex.exp ((v:ℂ)*Complex.I)*Complex.I‖ ≤ (1:ℝ)
      simp [Complex.norm_exp_ofReal_mul_I]
  have H := h.dist_le_mul (u*x) (u*y)
  simpa [charWave, dist_eq_norm, ← mul_sub, abs_mul, Real.norm_eq_abs] using H

section Single
variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem charFun_eq {X : S → ℝ} (hm : Measurable X) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, charWave u (X ω) ∂P := by
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp only [charWave, Complex.ofReal_mul]

omit [IsProbabilityMeasure P] in
theorem shifted_charFun {X : S → ℝ} (hm : Measurable X) (b u : ℝ) :
    charFun (P.map (fun ω => X ω+b)) u =
      charFun (P.map X) u * charWave u b := by
  rw [charFun_eq (hm.add_const b), charFun_eq hm, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ (fun ω => ?_))
  simp only [charWave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem characteristic_distance {X Y : S → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable (X-Y) P) (u : ℝ) :
    ‖charFun (P.map X) u - charFun (P.map Y) u‖ ≤ |u| * ∫ ω, |X ω-Y ω| ∂P := by
  have hw (Z : S → ℝ) (hm : Measurable Z) :
      Integrable (fun ω => charWave u (Z ω)) P :=
    Integrable.of_bound ((continuous_charWave u).measurable.comp hm).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (norm_charWave _ _).le)
  rw [charFun_eq hX, charFun_eq hY, ← integral_sub (hw X hX) (hw Y hY), ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ((hw X hX).sub (hw Y hY)).norm (hi.abs.const_mul _)
      (fun ω => phase_lipschitz u (X ω) (Y ω)))

end Single

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X Y : (n : ℕ) → Ω n → ℝ}
  {b : ℕ → ℝ} {m : ℝ} {v : ℝ≥0}

/-- Slutsky with row-dependent sample spaces and a deterministic shift. -/
theorem transfer_gaussian (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hi : ∀ n, Integrable (Y n - fun ω => X n ω + b n) (P n))
    (hlim : TendstoInDistribution X atTop id P (gaussianReal 0 v))
    (hb : Tendsto b atTop (𝓝 m))
    (he : Tendsto (fun n => ∫ ω, |Y n ω - (X n ω + b n)| ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop id P (gaussianReal m v) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hY n).aemeasurable) measurable_id.aemeasurable
  intro u
  have h₁ := hlim.tendsto_charFun u
  rw [Measure.map_id, charFun_gaussianReal] at h₁
  have h₂ := h₁.mul ((continuous_charWave u).continuousAt.tendsto.comp hb)
  have hdist : Tendsto (fun n => ‖charFun ((P n).map (Y n)) u -
      charFun ((P n).map (X n)) u * charWave u (b n)‖) atTop (𝓝 0) := by
    have H := he.const_mul |u|
    rw [mul_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => norm_nonneg _)
    intro n
    simpa only [shifted_charFun (hX n)] using
      characteristic_distance (hY n) ((hX n).add_const (b n)) (hi n) u
  have h3 := (tendsto_zero_iff_norm_tendsto_zero.mpr hdist).add h₂
  rw [zero_add] at h3
  rw [Measure.map_id, charFun_gaussianReal]
  have hg : Complex.exp ((u : ℂ) * (↑(0:ℝ)) * Complex.I - (v:ℝ) * (u:ℂ)^2 / 2) *
      charWave u m = Complex.exp (u * m * Complex.I - (v:ℝ) * (u:ℂ)^2 / 2) := by
    unfold charWave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hg]
  apply h3.congr'
  exact Eventually.of_forall (fun n => sub_add_cancel _ _)

end NonlinearEW
