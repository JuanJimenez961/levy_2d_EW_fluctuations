import NonlinearEW.CutoffLemma

/-!
# The exact weighted heat coefficient

The p-th power of the planar heat kernel has mass H_p times s^(1-p).
After changing from integration time to elapsed time, the exponential
weight contributes exp(-p r s). We retain the exact finite-horizon
integral, including the case r = 0.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff
variable {r t : ℝ}

def factor (r t : ℝ) := ENNReal.ofReal (Real.exp (r*t))

lemma factor_ne_top (r t : ℝ) : factor r t ≠ ∞ := ENNReal.ofReal_ne_top
lemma factor_pos (r t : ℝ) : 0 < factor r t := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma factor_cancel (r t : ℝ) : factor r t * factor (-r) t = 1 := by
  unfold factor
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

lemma factor_pow (hp : 0 ≤ p) (r t : ℝ) : factor r t ^ p = factor (p*r) t := by
  unfold factor
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp, ← Real.exp_mul,
    mul_comm (r*t),mul_assoc]

lemma factor_mono (hr : 0 ≤ r) (ht : t ≤ T) : factor r t ≤ factor r T :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hr))

lemma factor_le_one (hr : 0 ≤ r) (ht : 0 ≤ t) : factor (-r) t ≤ 1 := by
  unfold factor
  rw [← ENNReal.ofReal_one,neg_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht)))

def clock (p r T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (heatChaosHp 2 p) *
    ∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (Real.exp (-(p*r*s)) * s^(1-p))

lemma clock_mono (p r : ℝ) (ht : t ≤ T) : clock p r t ≤ clock p r T :=
  mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo_right ht))

private lemma reflect (t : ℝ) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ s in Ioo (0:ℝ) t, f (t-s)) = ∫⁻ s in Ioo (0:ℝ) t, f s := by
  let F := (Ioo (0:ℝ) t).indicator f
  have he : (Ioo (0:ℝ) t).indicator (fun s => f (t-s)) = fun s => F (t-s) := by
    funext s
    have h : t-s ∈ Ioo 0 t ↔ s ∈ Ioo 0 t := by
      simp only [mem_Ioo,sub_pos,sub_lt_self_iff,and_comm]
    simp only [F,indicator,h]
  rw [← lintegral_indicator measurableSet_Ioo,he,
    (Measure.measurePreserving_sub_left volume t).lintegral_comp
      (show Measurable F from hm.indicator measurableSet_Ioo),lintegral_indicator measurableSet_Ioo]

/-- Exact weighted heat convolution on a time exponential. -/
theorem convolution_exp (hp : 0 < p) (r : ℝ) (q : SpaceTime 2) :
    convolution p (fun u => factor (p*r) u.1) q =
      clock p r q.1 * factor (p*r) q.1 := by
  let f := fun s : ℝ => ENNReal.ofReal (Real.exp (-(p*r*s)) * s^(1-p))
  have hm : Measurable f := by unfold f; fun_prop
  have hγ : heatChaosGamma 2 p - 1 = 1-p := by unfold heatChaosGamma; norm_num
  have hs (s : ℝ) (h : s ∈ Ioo 0 q.1) :
      (∫⁻ y, heat (q.1-s) q.2 y^p * factor (p*r) s) =
        ENNReal.ofReal (heatChaosHp 2 p) * f (q.1-s) * factor (p*r) q.1 := by
    have ht := sub_pos.mpr h.2
    rw [lintegral_mul_const' _ _ (factor_ne_top _ _)]
    simp_rw [heat_rpow_eq_rescaled hp ht]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,heat_lintegral_eq_one (div_pos ht hp),
      mul_one,hγ]
    unfold factor f
    have hpos := heatChaosHp_pos (d:=2) hp
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show Real.exp (p*r*s) = Real.exp (-(p*r*(q.1-s))) * Real.exp (p*r*q.1) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  unfold convolution clock
  rw [setLIntegral_congr_fun measurableSet_Ioo hs,
    lintegral_mul_const' _ _ (factor_ne_top _ _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    reflect _ hm]

theorem clock_zero (hp : 0 < p) (hp2 : p < 2) (hT : 0 ≤ T) :
    clock p 0 T = ENNReal.ofReal (heatChaosHp 2 p * T^(2-p) / (2-p)) := by
  have hγ : heatChaosGamma 2 p = 2-p := by unfold heatChaosGamma; norm_num; ring
  have h := convolution_exp hp 0 (T,0)
  simp only [convolution,factor,mul_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one] at h
  rw [← h,lintegral_heat_pow_flat hp (by rw [hγ]; exact sub_pos.mpr hp2) hT, hγ]

lemma clock_finite (hp : 0 < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    clock p r T ≠ ∞ := by
  refine ne_top_of_le_ne_top ((clock_zero hp hp2 hT).trans_ne ENNReal.ofReal_ne_top) ?_
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
  simp only [mul_zero,zero_mul,neg_zero,Real.exp_zero,one_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.rpow_nonneg hs.1.le _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hp.le hr) hs.1.le))))

theorem clock_real (hp : 0 < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    clock p r T = ENNReal.ofReal
      (heatChaosHp 2 p * ∫ s in Ioo (0:ℝ) T, Real.exp (-(p*r*s)) * s^(1-p)) := by
  let f := fun s : ℝ => Real.exp (-(p*r*s)) * s^(1-p)
  have hm : Measurable f := by unfold f; fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.1.le _)
  have hi : IntegrableOn f (Ioo 0 T) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae
      (hnn.mono fun s hs => Real.eNorm_eq_ofReal hs)]
    apply lt_top_iff_ne_top.mpr
    intro ht
    exact clock_finite hp hp2 hr hT (ENNReal.mul_eq_top.mpr
      (Or.inl ⟨(ENNReal.ofReal_pos.mpr (heatChaosHp_pos hp)).ne',ht⟩))
  rw [ENNReal.ofReal_mul (heatChaosHp_pos hp).le,ofReal_integral_eq_lintegral_ofReal hi hnn]
  rfl

/-- The coefficient on the p-th powers, with lower mark zero allowed. -/
def coefficient (α β L p r T : ℝ) :=
  4 * ENNReal.ofReal (α * β^p * L^(p-α) / (p-α)) * clock p r T

lemma coefficient_finite (α β L : ℝ) (hp : 0 < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    coefficient α β L p r T ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    (clock_finite hp hp2 hr hT)

theorem coefficient_real (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hp : α < p) (hp2 : p < 2) (hr : 0 ≤ r) (hT : 0 ≤ T) :
    coefficient α β L p r T = ENNReal.ofReal
      (4 * α * β^p * L^(p-α) / (p-α) * heatChaosHp 2 p *
        ∫ s in Ioo (0:ℝ) T, Real.exp (-(p*r*s)) * s^(1-p)) := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  unfold coefficient
  rw [clock_real hp0 hp2 hr hT,← ENNReal.ofReal_ofNat (n:=4),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul
      (by positivity [zero_lt_one.trans hα,sub_pos.mpr hp])]
  congr 1
  ring

private lemma clock_rate (hp : 1 < p) (hp2 : p < 2) (hr : 0 < r) (T : ℝ) :
    clock p (r/p) T ≤ ENNReal.ofReal (heatMomentCost 2 p r) := by
  have hp0 := zero_lt_one.trans hp
  let q : SpaceTime 2 := (T,0)
  have he (u : SpaceTime 2) :
      heatMomentEnvelope 0 r p (fun _ => 1) u = 2 * factor r u.1 := by
    rw [heatMomentEnvelope,sub_zero,ENNReal.one_rpow,mul_one,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    rfl
  have h := flat_heatMomentConvolution hp (planar hp2) hr q
  simp_rw [he,mul_left_comm _ (2:ℝ≥0∞),lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at h
  have hh := convolution_exp hp0 (r/p) q
  rw [mul_div_cancel₀ _ hp0.ne'] at hh
  refine (ENNReal.mul_le_mul_iff_left (factor_pos r T).ne' (factor_ne_top r T)).mp ?_
  refine (ENNReal.mul_le_mul_iff_right (show (2:ℝ≥0∞) ≠ 0 by norm_num)
    ENNReal.ofNat_ne_top).mp ?_
  rw [← hh]
  exact h

/-- One rate works for every lower cutoff and every horizon. -/
theorem coefficient_quarter (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    coefficient α β L p (rate α β L p / p) T ≤ ENNReal.ofReal (1/4) := by
  have hK := cap_nonneg hα hβ hL hp
  have hk : α * β^p * L^(p-α) / (p-α) ≤ cap α β L p := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity [zero_lt_one.trans hα,sub_pos.mpr hp])
  refine le_trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hk))
    (clock_rate (hα.trans hp) hp2 (rate_pos hα hβ hL hp hp2) T)) ?_
  rw [← ENNReal.ofReal_ofNat (n:=4), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (contract hα hβ hL hp hp2)

theorem coefficient_half (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hp : α < p) (hp2 : p < 2) (T : ℝ) :
    coefficient α β L p (rate α β L p / p) T < (ENNReal.ofReal (1/2))^p := by
  refine lt_of_le_of_lt (coefficient_quarter hα hβ hL hp hp2 T) ?_
  rw [show ENNReal.ofReal (1/4) = (ENNReal.ofReal (1/2))^(2:ℝ) by
    rw [ENNReal.rpow_two,← ENNReal.ofReal_pow (by norm_num)]
    norm_num]
  exact ENNReal.rpow_lt_rpow_of_exponent_gt (by positivity) (by norm_num) hp2

end Cutoff
end NonlinearEW.White
