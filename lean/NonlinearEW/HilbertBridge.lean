import NonlinearEW.BandPoint
import StablePAM.Moments.GeneralMoment

/-!
# A uniform bridge estimate at weak coupling

The fixed exponential rate one is a supersolution as soon as the small
mark moment times the heat-kernel pole is small. This retuning of the
StablePAM kernel moment argument avoids a rate diverging as p tends to
two. The tilted estimate allows any weight depending on the past.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sobolev.High
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {ν : Measure ℝ} [SFinite ν]
  {w : ℝ → ℝ≥0∞} {c K p e r : ℝ}

def bridge (p r : ℝ) (v : Space 2) (q : SpaceTime 2) :=
  ENNReal.ofReal (2 * Real.exp (q.1 - r)) * heat (q.1 - r) q.2 v ^ p

lemma bridge_conv (hp : 1 < p) (hp2 : p < 2) (r : ℝ) (v : Space 2) (q : SpaceTime 2) :
    (∫⁻ s in Ioo r q.1, ∫⁻ y, heat (q.1 - s) q.2 y ^ p * bridge p r v (s,y)) ≤
      ENNReal.ofReal (2 * Real.exp (q.1 - r) * (4 * Real.Gamma (2-p))) *
        heat (q.1 - r) q.2 v ^ p := by
  let B := fun s => ENNReal.ofReal (2 * Real.exp (s-r)) *
    ENNReal.ofReal (((q.1-s)*(s-r)/(q.1-r)) ^ (-(p-1)))
  have hB : Measurable B := by unfold B; fun_prop
  have hs : (∫⁻ s in Ioo r q.1, B s) ≤
      ENNReal.ofReal (2 * Real.exp (q.1-r) * (4 * Real.Gamma (2-p))) := by
    simpa only [B,one_mul,div_one,Real.one_rpow,show 1-(p-1)=2-p by ring] using
      lintegral_Ioo_bridge (by linarith : 0 ≤ p-1) (by linarith) zero_lt_one r q.1
  refine le_trans (b := ∫⁻ s in Ioo r q.1, B s * heat (q.1-r) q.2 v ^ p) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioo (fun s h => ?_)
    have hb := lintegral_heat_rpow_mul_heat_rpow_le (sub_nonneg.mpr hp.le)
      (sub_pos.mpr h.2) (sub_pos.mpr h.1) q.2 v
    rw [show 1+(p-1)=p by ring,show q.1-s+(s-r)=q.1-r by ring,
      show ((2 : ℕ) : ℝ)*(p-1)/2=p-1 by push_cast; ring] at hb
    simp only [bridge,B]
    simp_rw [mul_left_comm (heat (q.1-s) q.2 _ ^ p) (ENNReal.ofReal _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_assoc]
    exact mul_le_mul' le_rfl hb
  · rw [lintegral_mul_const _ hB]
    exact mul_le_mul' hs le_rfl

omit [SFinite ν] in
lemma bridge_super (hp : 1 < p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hκ : (∫⁻ z, w z ^ p ∂ν) ≤ ENNReal.ofReal K)
    (hs : 8*K*Real.Gamma (2-p) ≤ 1) (v : Space 2) (q : SpaceTime 2) (hq : r ≤ q.1) :
    heat (q.1-r) q.2 v ^ p + (∫⁻ z, w z ^ p ∂ν) *
      (∫⁻ s in Ioo r q.1, ∫⁻ y, heat (q.1-s) q.2 y ^ p * bridge p r v (s,y)) ≤
        bridge p r v q := by
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hp2)
  apply (add_le_add le_rfl (mul_le_mul' hκ (bridge_conv hp hp2 r v q))).trans
  have he : 1 + K * (2 * Real.exp (q.1-r) * (4 * Real.Gamma (2-p))) ≤
      2 * Real.exp (q.1-r) := by
    have ht := Real.one_le_exp (sub_nonneg.mpr hq)
    nlinarith only [ht,mul_le_mul_of_nonneg_left hs (Real.exp_pos (q.1-r)).le]
  rw [bridge,← mul_assoc,← one_add_mul,← ENNReal.ofReal_mul hK,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl

theorem bridge_moment
    (hM : MeckeAfter r N P ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod ν)))
    (hw : Measurable w) (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (hp : 1 < p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hκ : (∫⁻ z, w z ^ p ∂ν) ≤ ENNReal.ofReal K)
    (hs : 8*K*Real.Gamma (2-p) ≤ 1) (v : Space 2) (q : SpaceTime 2) (hq : r ≤ q.1) :
    (∫⁻ ω, solK heat w c (N ω) (r,v) q ^ p ∂P) ≤ P univ * bridge p r v q := by
  have h := lintegral_sol_add_rpow_le heat w r (kprof heat r v) hM isTransitionDensity_heat
    hw (isHarmonic_kprof heat isTransitionDensity_heat r v) 0 hc hC
    (sub_pos.mpr hp) (by linarith) (0 : Measure Profile.Z) q hq
  simp only [zero_add,show 1+(p-1)=p by ring] at h
  refine h.trans (mul_le_mul' le_rfl (iSup_le fun k => ?_))
  apply BK_le_of_supersolution heat w r (kprof heat r v) 0 (p-1) _ 0
    (b := bridge p r v) _ k q hq
  intro a ha
  simp only [sol_zero,solK_zero,show 1+(p-1)=p by ring]
  exact bridge_super hp hp2 hK hκ hs v a ha
theorem bridge_weighted
    (hM : SatisfiesMecke N P ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod ν)))
    (hw : Measurable w) (hc : 0 ≤ c) (hC : ∫⁻ z, w z ∂ν = ENNReal.ofReal c)
    (hp : 1 < p) (hp2 : p < 2) (hK : 0 ≤ K)
    (hκ : (∫⁻ z, w z ^ p ∂ν) ≤ ENNReal.ofReal K)
    (hs : 8*K*Real.Gamma (2-p) ≤ 1) (he : 0 < e) (hep : e < p)
    (H : Measure Profile.Z → ℝ≥0∞) (hm : Measurable fun ω => H (N ω))
    (hi : ∀ ω z, r < z.1 → H (N ω + Measure.dirac z) = H (N ω))
    (v : Space 2) (q : SpaceTime 2) (hq : r ≤ q.1) :
    (∫⁻ ω, solK heat w c (N ω) (r,v) q ^ e * H (N ω) ∂P) ≤
      (∫⁻ ω, H (N ω) ∂P) * bridge e r v q := by
  let μ := P.withDensity fun ω => H (N ω)
  have hZ := (measurable_solK_kernel heat w measurable_heat hw c N).comp
    (show Measurable fun ω : Ω => (((r,v),q),ω) by fun_prop)
  simp only [Function.comp_def] at hZ
  have hμ := (meckeAfter_of_satisfiesMecke hM r).withDensity H hm hi
  have hhigh := bridge_moment hμ hw hc hC hp hp2 hK hκ hs v q hq
  have h₀ := div_pos he (he.trans hep)
  have h₁ := (div_lt_one (he.trans hep)).mpr hep
  have hlow := lintegral_rpow_le_rpow_lintegral_mul (μ := μ) hZ he hep
  have heq : (∫⁻ ω, solK heat w c (N ω) (r,v) q ^ e * H (N ω) ∂P) =
      ∫⁻ ω, solK heat w c (N ω) (r,v) q ^ e ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hm (hZ.pow_const _)]
    exact lintegral_congr fun _ => mul_comm _ _
  rw [heq,← withDensity_univ (P := P) (fun ω => H (N ω))]
  apply (hlow.trans (mul_le_mul' (ENNReal.rpow_le_rpow hhigh h₀.le) le_rfl)).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ h₀.le,mul_right_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ h₀.le (by linarith),
    show e / p + (1 - e / p) = 1 by ring, ENNReal.rpow_one,bridge,bridge,
    ENNReal.mul_rpow_of_nonneg _ _ h₀.le,← ENNReal.rpow_mul,
    mul_div_cancel₀ _ (he.trans hep).ne']
  have hE := Real.one_le_exp (sub_nonneg.mpr hq)
  exact mul_le_mul' le_rfl (mul_le_mul' (ofReal_rpow_le_self (by linarith) h₀.le h₁.le) le_rfl)

end NonlinearEW.Sobolev.High
