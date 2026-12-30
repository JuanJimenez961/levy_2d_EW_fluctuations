import NonlinearEW.StableBasis
import LevyIntegration.DaniellCriterion
import StablePAM.Noise.DeterministicMarks

/-!
# Stable drift and jump bounds

All marks are positive but the test value h may have either sign. For the
fully centered basis the drift at h cancels exactly the first moment
of jumps with |hz| greater than one. The same calculation gives the
pathwise integrability criterion.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

open LevyIntegration
variable {α : ℝ}

def large (h z : ℝ) := LevyIntegration.above 0 (h*z)

theorem large_eq {h z : ℝ} (hh : h ≠ 0) (hz : 0 < z) :
    large h z = h * (Ioi |h|⁻¹).indicator id z := by
  simp only [large, LevyIntegration.above,Nat.cast_zero,zero_add,div_one,abs_mul,
    abs_of_pos hz, ← inv_lt_iff_one_lt_mul₀' (abs_pos.mpr hh)]
  by_cases hm : z ∈ Ioi |h|⁻¹
  · rw [indicator_of_mem hm,ite_eq_left (show |h|⁻¹ < z from hm),id]
  · rw [indicator_of_notMem hm,ite_eq_right (show ¬|h|⁻¹ < z from hm),mul_zero]

theorem large_int (ha : 1 < α) (h : ℝ) : Integrable (large h) (levyMeasure α) := by
  by_cases hh : h = 0
  · unfold large; simp [hh,LevyIntegration.above]
  exact ((integrable_mark_above ha (inv_pos.mpr (abs_pos.mpr hh))).const_mul h).congr
    ((positive_marks α).mono fun _ hz => (large_eq hh hz).symm)

theorem large_one (ha : 1 < α) :
    (∫ z, large 1 z ∂levyMeasure α) = α / (α-1) := by
  refine Eq.trans (integral_congr_ae (g:=(Ioi (1:ℝ)).indicator id) ?_) ?_
  · filter_upwards [positive_marks α] with z hz
    simp [large_eq one_ne_zero hz]
  · rw [integral_indicator measurableSet_Ioi]
    exact big_drift ha

theorem split (h z : ℝ) :
    χ (h*z) - h * χ z = h * large 1 z - large h z := by
  simp only [χ,large,LevyIntegration.above,one_mul,Nat.cast_zero,zero_add,div_one,
    ← not_le,ite_not]
  split_ifs <;> ring

theorem scale {b : ℝ} (hb : 0 < b) (p α : ℝ) :
    b ^ p * b⁻¹ ^ (p-α) = b ^ α := by
  rw [Real.inv_rpow hb.le,Real.rpow_sub hb,inv_div]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb p).ne'

def bigConstant (α : ℝ) := ENNReal.ofReal (α / (α-1))
def smallConstant (α : ℝ) := ENNReal.ofReal (α / (2-α))

theorem large_mass (ha : 1 < α) (h : ℝ) :
    (∫⁻ z, ‖large h z‖ₑ ∂levyMeasure α) = bigConstant α * ‖h‖ₑ ^ α := by
  have ha0 := zero_lt_one.trans ha
  by_cases hh : h = 0
  · simp [hh, large,LevyIntegration.above,ENNReal.zero_rpow_of_pos ha0]
  have hu := abs_pos.mpr hh
  have hm := lintegral_weightTop ha hu.le (inv_pos.mpr hu)
  refine Eq.trans (lintegral_congr_ae ?_) (hm.trans ?_)
  · filter_upwards [positive_marks α] with z hz
    rw [large_eq hh hz,Real.eNorm_eq_ofReal_abs,weightTop]
    by_cases hx : z ∈ Ioi |h|⁻¹
    · rw [indicator_of_mem hx,indicator_of_mem hx,id,abs_mul,abs_of_pos hz]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,abs_zero,ENNReal.ofReal_zero]
  · have hx := scale hu 1 α
    rw [Real.rpow_one] at hx
    rw [bigConstant, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg hu.le ha0.le,
      ← ENNReal.ofReal_mul (div_nonneg ha0.le (sub_nonneg.mpr ha.le)),massTop,← hx]
    congr 1
    ring

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] [P.IsComplete]
  {N : Kernel Ω (Raw d)} [IsSFiniteKernel N] (hN : SatisfiesMecke N P (intensity d α))
  (ha : 1 < α) (hb : α < 2)

theorem drift_large (h : ℝ) :
    (basis hN ha hb).drift h = -∫ z, large h z ∂levyMeasure α := by
  change -(α/(α-1)) * h +
    (∫ z, χ (h*z) - h * χ z ∂levyMeasure α) = _
  simp_rw [split]
  rw [integral_sub ((large_int ha 1).const_mul h) (large_int ha h),
    integral_const_mul,large_one ha]
  ring

theorem drift_mass (h : ℝ) :
    ‖(basis hN ha hb).drift h‖ₑ = bigConstant α * ‖h‖ₑ ^ α := by
  rw [drift_large, eNorm_neg, ← large_mass ha h]
  have hint := large_int ha h
  have he : |∫ z, large h z ∂levyMeasure α| = ∫ z, |large h z| ∂levyMeasure α := by
    rcases le_total 0 h with hp | hp
    · have hn : 0 ≤ᵐ[levyMeasure α] large h := by
        filter_upwards [positive_marks α] with z hz
        change 0 ≤ large h z
        unfold large LevyIntegration.above
        split <;> positivity
      rw [abs_of_nonneg (integral_nonneg_of_ae hn)]
      exact integral_congr_ae (hn.mono fun _ hx => (abs_of_nonneg hx).symm)
    · have hn : large h ≤ᵐ[levyMeasure α] 0 := by
        filter_upwards [positive_marks α] with z hz
        change large h z ≤ 0
        unfold large LevyIntegration.above
        split
        · exact mul_nonpos_of_nonpos_of_nonneg hp hz.le
        · exact le_rfl
      rw [abs_of_nonpos (integral_nonpos_of_ae hn), ← integral_neg]
      exact integral_congr_ae (hn.mono fun _ hx => (abs_of_nonpos hx).symm)
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [he,ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun z => abs_nonneg _)]

end NonlinearEW.Transport
