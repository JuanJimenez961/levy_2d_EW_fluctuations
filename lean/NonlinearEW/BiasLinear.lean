import NonlinearEW.BiasMecke

/-! The medium jumps give a positive contribution of order 2−α after subtracting the Gaussian expectation. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable {u v : ℝ} (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hM : 2 ≤ M)
  (hl : M^(2-α) ≤ 2) (hb : a ≤ 2*Stein.cutoff α)
  (hu : 0 < u) (hs : 6*(variance D:ℝ)*u^2 ≤ 1)

lemma derivative_expectation {X : Ω → ℝ} (hX : Measurable X)
    (hi : Integrable (fun ω => X ω ^ 2) P) (hu : 0 < u)
    (hv : 6*v*u^2 ≤ 1) (hX₂ : (∫ ω, X ω ^ 2 ∂P) ≤ 2*v) :
    u/2 ≤ ∫ ω, dF u (X ω) ∂P := by
  have hm := Stein.bounded_int (P:=P) hX (dF_meas u) (dF_bound hu)
  have hj : Integrable (fun ω => 1-u^2*X ω^2) P :=
    (integrable_const _).sub (hi.const_mul _)
  have h := integral_mono (hj.const_mul u) hm (fun ω => dF_lower hu _)
  rw [integral_const_mul,integral_sub (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h
  refine le_trans ?_ h
  rw [show u/2 = u * (1/2) by ring]
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left hX₂ (sq_nonneg u)]) hu.le

def drift := (variance D:ℝ)*Real.log 2 / 4

lemma drift_pos (hv : 0 < variance D) : 0 < drift D :=
  div_pos (mul_pos (show 0 < (variance D:ℝ) from hv) (Real.log_pos (by norm_num))) (by norm_num)

include hα h₂ in
lemma extra_variance (hv : 0 < variance D) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 2*drift D * (2-α) ≤
      varCut D α (2*Stein.cutoff α) - varCut D α a - (variance D:ℝ) := by
  have h := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (drift_pos D hv)) (sub_pos.mpr h₂)
  filter_upwards [(varCut_zero D h₂).eventually_lt_const h] with a ha
  rw [variance_scaled D hα h₂ (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  unfold drift at *
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log 2*(2-α)))
    (NNReal.coe_nonneg (variance D))]

include hN hα h₂ ha hM hl hb hu hs in
lemma linear_lower (hv : 0 < variance D) (he : 2*drift D * (2-α) ≤
      varCut D α (2*Stein.cutoff α) - varCut D α a - (variance D:ℝ)) :
    u*drift D * (2-α) - u^2 * (thirdCost D * (2-α)) ≤
      ∫ ω, H (variance D) u (J D α a (M*Stein.cutoff α) (N ω)) ∂P := by
  let b := M*Stein.cutoff α
  let X := fun ω => J D α a b (N ω)
  have hm : Measurable X := J_meas D _ _ _
  have hc : 2*Stein.cutoff α ≤ b := mul_le_mul_of_nonneg_right hM (cutoff_pos hα h₂).le
  have hi : Integrable X P := J_int D hN hα h₂ ha (hb.trans hc)
  have h₂' := J_second D hN hα h₂ ha (by linarith : 0 ≤ M) (hb.trans hc) hl
  have he' := derivative_expectation hm h₂'.1 hu hs h₂'.2
  have hi₁ : Integrable (fun ω => X ω*F u (X ω)) P :=
    hi.mul_bdd ((F_meas u).comp hm).aestronglyMeasurable (ae_of_all _ fun _ => F_bound _ _)
  have hi₂ := Stein.bounded_int (P:=P) hm (dF_meas u) (dF_bound hu)
  change _ ≤ ∫ ω, X ω*F u (X ω) - (variance D:ℝ)*dF u (X ω) ∂P
  rw [integral_sub hi₁ (hi₂.const_mul _),integral_const_mul]
  have h := linear_mecke D hN hα h₂ ha hb hc hu
  have h₀ := mul_le_mul he he' (by positivity)
    (le_trans (by positivity [drift_pos D hv,sub_pos.mpr h₂]) he)
  change (varCut D α _ - varCut D α a) * (∫ ω, dF u (X ω) ∂P) - _ ≤
    ∫ ω, X ω*F u (X ω) ∂P at h
  linarith

end NonlinearEW.Sharp.Bias
