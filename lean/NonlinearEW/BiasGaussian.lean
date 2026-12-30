import NonlinearEW.BiasConvex

/-! The Gaussian expectation vanishes by integration by parts. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {v : ℝ≥0} {u : ℝ}

lemma H_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hu : 0 < u) (hX : Integrable X P) (v : ℝ) :
    Integrable (fun ω => H v u (X ω)) P := by
  have hi : Integrable (fun ω => X ω * F u (X ω)) P :=
    hX.mul_bdd ((F_meas u).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable (ae_of_all _ (fun ω => F_bound u _))
  have hi' : Integrable (fun ω => dF u (X ω)) P :=
    (integrable_const u).mono' ((dF_meas u).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (ae_of_all _ (fun ω => dF_bound hu _))
  exact hi.sub (hi'.const_mul v)

lemma endpoint (u : ℝ) {l : Filter ℝ} (hl : Tendsto (Stein.ρ v) l (𝓝 0)) :
    Tendsto (fun x => -(v:ℝ)*Stein.ρ v x*F u x) l (𝓝 0) := by
  have h := ((hl.const_mul (-(v:ℝ))).norm.mul_const (Real.pi/2))
  simp only [mul_zero,norm_zero,zero_mul] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F_bound _ _) (norm_nonneg _)

theorem gaussian_zero (hv : 0 < v) (hu : 0 < u) :
    ∫ x, H v u x ∂gaussianReal 0 v = 0 := by
  let G := fun x => -(v:ℝ)*Stein.ρ v x*F u x
  have hv' : 0 < (v:ℝ) := hv
  have hd (x : ℝ) : HasDerivAt G (Stein.ρ v x * H v u x) x := by
    convert! ((Stein.density_deriv hv x).const_mul (-(v:ℝ))).mul (first u x) using 1
    unfold H
    field_simp
    ring
  have hm : Integrable (H v u) (gaussianReal 0 v) :=
    H_int hu (X:=fun x => x) (gaussian_int v) _
  have hb : Tendsto (Stein.ρ v) atBot (𝓝 0) := by
    simpa only [Function.comp_def,Stein.even] using
      (Stein.density_zero hv).comp (tendsto_neg_atBot_atTop (G:=ℝ))
  have he := integral_of_hasDerivAt_of_tendsto hd (Stein.weighted_integrable hv hm)
    (endpoint u hb) (endpoint u (Stein.density_zero hv))
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simpa only [smul_eq_mul,Stein.ρ,sub_self] using he

theorem normalized_zero (hv : 0 < v) (hu : 0 < u) :
    ∫ x, normalized v u x ∂gaussianReal 0 v = 0 := by
  simp only [normalized,integral_div,gaussian_zero hv hu,zero_div]

end NonlinearEW.Sharp.Bias
