import NonlinearEW.AnalysisImports
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The exponential integral and the threshold for the two series

The constant of integration at the singular endpoint is fixed by
the logarithmic integral for the Euler–Mascheroni constant.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace NonlinearEW.Positive

def E1 (x : ℝ) : ℝ := ∫ s in Ioi x, exp (-s) / s

def radius : ℝ := exp (-eulerMascheroniConstant)

def critical : ℝ := 4 * π * radius

theorem radius_pos : 0 < radius := exp_pos _

theorem critical_pos : 0 < critical := mul_pos (by positivity) radius_pos

theorem integrable_E1 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s => exp (-s) / s) (Ioi x) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi x).div_const x)
    ((show Measurable (fun s : ℝ => exp (-s) / s) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : x < s)
  rw [norm_of_nonneg (div_pos (exp_pos _) (hx.trans hs)).le]
  exact div_le_div_of_nonneg_left (exp_pos _).le hx hs.le

theorem tendsto_E1_infty : Tendsto E1 atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

theorem hasDerivAt_E1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt E1 (-(exp (-x) / x)) x := by
  have hm : StronglyMeasurable (fun s : ℝ => exp (-s) / s) := by fun_prop
  have hc : ContinuousAt (fun s : ℝ => exp (-s) / s) x := by fun_prop (disch := exact hx.ne')
  have hd := intervalIntegral.integral_hasDerivAt_left
    IntervalIntegrable.refl hm.stronglyMeasurableAtFilter hc
  refine (hd.add_const (E1 x)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y (hy : 0 < y)
  simp only [E1, ← intervalIntegral.integral_Ioi_sub_Ioi'
    (integrable_E1 hy) (integrable_E1 hx), sub_add_cancel]

theorem strictAntiOn_E1 : StrictAntiOn E1 (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx =>
    (hasDerivAt_E1 hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(hasDerivAt_E1 h).deriv]
  exact neg_neg_of_pos (div_pos (exp_pos _) h)

theorem E1_pos {x : ℝ} (hx : 0 < x) : 0 < E1 x := by
  have h : 0 < x + 1 := by linarith
  refine lt_of_le_of_lt ?_ (strictAntiOn_E1 hx h (by linarith : x < x + 1))
  exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
    (div_pos (exp_pos _) (lt_trans h hs)).le

private theorem integrable_log_exp :
    IntegrableOn (fun s => log s * exp (-s)) (Ioi 0) := by
  by_contra h
  have he := eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h] at he
  linarith [one_half_lt_eulerMascheroniConstant]

private theorem log_exp_tendsto :
    Tendsto (fun s : ℝ => log s * exp (-s)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    exact mul_nonneg (log_nonneg hs) (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (log_le_self hs) (exp_pos _).le

theorem E1_parts {x : ℝ} (hx : 0 < x) :
    E1 x + log x * exp (-x) = ∫ s in Ioi x, log s * exp (-s) := by
  have hp := integral_Ioi_mul_deriv_eq_deriv_mul
    (a' := log x * exp (-x)) (b' := 0) (u := log) (u' := fun s => s⁻¹)
    (v := fun s => exp (-s)) (v' := fun s => -exp (-s)) (a := x)
    (fun s hs => hasDerivAt_log (lt_trans hx hs).ne')
    (fun s _ => by simpa using (hasDerivAt_id' s).neg.exp)
  have hi : IntegrableOn (fun s => log s * exp (-s)) (Ioi x) :=
    integrable_log_exp.mono_set (Ioi_subset_Ioi hx.le)
  have hp' := hp (by simpa [Pi.mul_def] using hi.neg)
    (by simpa [Pi.mul_def, div_eq_mul_inv, mul_comm] using integrable_E1 hx)
    (((continuousAt_log hx.ne').mul (continuousAt_id.neg.rexp)).continuousWithinAt
      (s := Ioi x)) log_exp_tendsto
  simp only [mul_neg, integral_neg, zero_sub] at hp'
  simp only [E1, div_eq_mul_inv, mul_comm _ (_⁻¹)]
  linarith

private theorem tendsto_tail_log :
    Tendsto (fun x => ∫ s in Ioi x, log s * exp (-s)) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
  have hi : IntegrableOn (fun s => log s * exp (-s)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integrable_log_exp.mono_set Ioc_subset_Ioi_self
  have h := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le zero_le_one] at h
  have ht := (h 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  rw [intervalIntegral.integral_same] at ht
  have hs : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] (0:ℝ) :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)
  have ht' := (ht.mono_left hs).const_sub (-eulerMascheroniConstant)
  rw [sub_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [eulerMascheroniConstant_eq_neg_integral_log, neg_neg,
    ← intervalIntegral.integral_Ioi_sub_Ioi integrable_log_exp hx.le, sub_sub_cancel]

theorem E1_at_zero :
    Tendsto (fun x => E1 x + log x) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have hsmall : Tendsto (fun x : ℝ => log x * (1 - exp (-x))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds zero_lt_one)] with x (hx : 0 < x) (hx' : x < 1)
      exact mul_le_mul_of_nonpos_left (by linarith [add_one_le_exp (-x)]) (log_nonpos hx.le hx'.le)
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds zero_lt_one)] with x (hx : 0 < x) (hx' : x < 1)
      exact mul_nonpos_of_nonpos_of_nonneg (log_nonpos hx.le hx'.le)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have ht := tendsto_tail_log.add hsmall
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← E1_parts hx]
  ring

end NonlinearEW.Positive
