import NonlinearEW.Wasserstein

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

/-- Density at variance v. -/
def ρ (v : ℝ≥0) := gaussianPDFReal 0 v

theorem pos (hv : 0<v) (x : ℝ) : 0 < ρ v x := gaussianPDFReal_pos 0 v x hv.ne'

theorem even (v : ℝ≥0) (x : ℝ) : ρ v (-x) = ρ v x := by
  simp [ρ,gaussianPDFReal]

theorem weighted_integrable (hv : 0<v) (hf : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x => ρ v x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 hv.ne',
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa [gaussianPDF,ρ, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using hf

theorem first_moment (hv : 0<v) : Integrable (fun x => ρ v x * x) :=
  weighted_integrable hv (gaussian_int v)

theorem density_deriv (hv : 0<v) (x : ℝ) :
    HasDerivAt (ρ v) (-x / v * ρ v x) x := by
  have hp : 0 < (v:ℝ) := hv
  unfold ρ gaussianPDFReal
  simp only [sub_zero]
  convert! (((((hasDerivAt_id' x).pow 2).neg.div_const (2*(v:ℝ))).exp).const_mul
    (√(2 * Real.pi * (v:ℝ)))⁻¹) using 1
  norm_num
  ring

theorem density_zero (hv : 0<v) : Tendsto (ρ v) atTop (𝓝 0) := by
  have hp : 0 < (v:ℝ) := hv
  have ht : Tendsto (fun x : ℝ => x^2/(2*(v:ℝ))) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by positivity)
  simpa only [ρ,gaussianPDFReal_def,sub_zero,neg_div,Function.comp_def,mul_zero]
    using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (√(2*Real.pi*v))⁻¹

theorem truncated_first (hv : 0<v) (x : ℝ) :
    ∫ t in Ioi x, ρ v t * t = v * ρ v x := by
  have hd (t : ℝ) (_ : t ∈ Ici x) :
      HasDerivAt (fun s => -(v:ℝ) * ρ v s) (ρ v t * t) t := by
    convert! (density_deriv hv t).const_mul (-(v:ℝ)) using 1
    have hp : 0 < (v:ℝ) := hv
    field_simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (first_moment hv).integrableOn
    ((density_zero hv).const_mul (-(v:ℝ)))
  simpa using h

theorem excess_int (hv : 0<v) (x : ℝ) : Integrable (fun t => ρ v t * (t-x)) := by
  simp_rw [mul_sub]
  exact (first_moment hv).sub ((integrable_gaussianPDFReal 0 v).mul_const x)

/-- The integrated Gaussian tail bound needed for the derivative in Stein's equation. -/
theorem excess_bound (hv : 0<v) (hx : 0≤x) :
    x^2 * (∫ t in Ioi x, ρ v t * (t-x)) ≤ (v:ℝ)^2 * ρ v x := by
  have hp : 0 < (v:ℝ) := hv
  have hc : Continuous (ρ v) := continuous_iff_continuousAt.mpr
    fun x => (density_deriv hv x).continuousAt
  let G (t : ℝ) := (v:ℝ) * x * ((t-x)*ρ v t)
  let G' (t : ℝ) := ((v:ℝ)*x-x*t*(t-x))*ρ v t
  let H (t : ℝ) := (v:ℝ)*(ρ v t*t) - x^2*(ρ v t*(t-x))
  have hd (t : ℝ) : HasDerivAt G (G' t) t := by
    unfold G G'
    convert! (((hasDerivAt_id' t).sub_const x).mul (density_deriv hv t)).const_mul
      ((v:ℝ)*x) using 1
    field_simp
    ring
  have hi : Integrable H := ((first_moment hv).const_mul (v:ℝ)).sub
    ((excess_int hv x).const_mul (x^2))
  have h0 : 0 ≤ ∫ t in Ioi x, H t := by
    refine ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi x hi.integrableOn
      tendsto_id) ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    have hi' : IntervalIntegrable G' volume x y :=
      (show Continuous G' by unfold G'; fun_prop).intervalIntegrable x y
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi'
    refine le_trans ?_ (intervalIntegral.integral_mono_on hy hi' hi.intervalIntegrable ?_)
    · rw [id_eq,he]
      have hy' := pos hv y
      simp only [G, sub_self, zero_mul, mul_zero,sub_zero]
      exact mul_nonneg (mul_nonneg hp.le hx) (mul_nonneg (sub_nonneg.mpr hy) hy'.le)
    intro t ht
    have ht' := sub_nonneg.mpr ht.1
    exact sub_nonneg.mp (show 0 ≤ H t - G' t by
      convert! mul_nonneg (mul_nonneg ht' (add_nonneg hp.le (mul_nonneg hx ht')))
        (pos hv t).le using 1
      unfold H G'
      ring)
  unfold H at h0
  rw [integral_sub ((first_moment hv).const_mul _).integrableOn
    ((excess_int hv x).const_mul _).integrableOn,integral_const_mul,integral_const_mul,
    truncated_first hv] at h0
  simpa only [sq,mul_assoc] using sub_nonneg.mp h0
end Stein
end NonlinearEW
