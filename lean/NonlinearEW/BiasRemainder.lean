import NonlinearEW.SharpSecondDensePoint
import NonlinearEW.BiasLinear

/-! A lower bound in terms of a bounded part of the squared nonlinear error. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable {u v x R : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hsmall : 6*v*u^2 ≤ 1)


include hu hv hsmall in
lemma trunc_le (hR : u*(R+R) ≤ 1) (x y : ℝ) :
    u/8 * Thin.boundedSquare R (x-y) y ≤ H v u x - H v u y - (x-y)*dH v u y := by
  unfold Thin.boundedSquare
  split
  · next h =>
      simpa only [add_sub_cancel] using
        local_tangent hu hv hsmall hR h.1 h.2
  · simpa only [mul_zero,add_sub_cancel] using tangent hu hv hsmall y (x-y)

include hu hv hsmall in
lemma expected_remainder {X Z : Ω → ℝ}
    (hR : u*(R+R) ≤ 1) (hX : Integrable X P) (hZ : Integrable Z P) :
    u/8 * (∫ ω, Thin.boundedSquare R (X ω-Z ω) (Z ω) ∂P) ≤
      (∫ ω, H v u (X ω) ∂P) - (∫ ω, H v u (Z ω) ∂P) -
        ∫ ω, (X ω-Z ω)*dH v u (Z ω) ∂P := by
  have hi : Integrable (fun ω => (X ω-Z ω)*dH v u (Z ω)) P :=
    (hX.sub hZ).mul_bdd
      ((dH_meas v u).comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      (c := lipConst) (ae_of_all _ (fun ω => by
        simp only [Real.norm_eq_abs]
        exact dH_bound hv hsmall _))
  have hf := H_int hu hX v
  have hg := H_int hu hZ v
  have hfg : Integrable (fun ω => H v u (X ω)-H v u (Z ω)) P := hf.sub hg
  rw [← integral_const_mul, ← integral_sub hf hg, ← integral_sub hfg hi]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (by positivity) (Thin.boundedSquare_nn _ _ _))
    (hfg.sub hi) (ae_of_all _ fun ω => trunc_le hu hv hsmall hR _ _)

end NonlinearEW.Sharp.Bias
