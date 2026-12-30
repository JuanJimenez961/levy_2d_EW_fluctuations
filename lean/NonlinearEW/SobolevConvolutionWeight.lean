import NonlinearEW.SobolevYoung
import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier convolution and polynomial weights for smooth multipliers
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

def asSchwartz (φ : Cutoff E) : 𝓢(E,ℂ) :=
  (show HasCompactSupport (Complex.ofRealCLM ∘ φ.val) from φ.compact.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.smooth)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma asSchwartz_apply (φ : Cutoff E) (x : E) : asSchwartz φ x = φ.val x := rfl

lemma convolution_formula (φ : Cutoff E) (f : 𝓢(E,ℂ)) (x : E) :
    𝓕 (⇑(φ.times f)) x = ∫ y, 𝓕⁻ (asSchwartz φ) y * 𝓕 (⇑f) (x+y) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have hp : SchwartzMap.pairing B (asSchwartz φ) f = φ.times f := by
    ext z
    rw [SchwartzMap.pairing_apply_apply,Cutoff.times_apply,Complex.real_smul]
    rfl
  have he : SchwartzMap.convolution B (𝓕⁻ (asSchwartz φ)) (𝓕⁻ f) = 𝓕⁻ (φ.times f) := by
    rw [SchwartzMap.convolution]
    simp [hp]
  have hh := SchwartzMap.convolution_apply B (𝓕⁻ (asSchwartz φ)) (𝓕⁻ f) (-x)
  rw [he,SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,
    convolution_def] at hh
  rw [hh]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_coe f,Real.fourierInv_eq_fourier_neg,
    show -(-x-y) = x+y by abel]
  rfl

section Weight
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def weight (r : ℝ) (x : E) := (1 + ‖x‖^2) ^ (r/2)

lemma weight_pos (r : ℝ) (x : E) : 0 < weight r x := by unfold weight; positivity

lemma weight_cancel (r : ℝ) (x : E) : weight (-r) x * weight r x = 1 := by
  rw [weight,weight,neg_div,Real.rpow_neg (by positivity),inv_mul_cancel₀ (by positivity)]

lemma weight_shift (hr : 0 ≤ r) (x y : E) :
    weight (-r) x ≤ (2:ℝ)^(r/2) * weight r y * weight (-r) (x+y) := by
  have hh : 1 + ‖x+y‖^2 ≤ 2 * (1 + ‖x‖^2) * (1 + ‖y‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
      sq_nonneg (‖x‖ - ‖y‖),mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  have hv' := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ r/2 by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity)
    (by positivity)] at hv'
  apply le_of_mul_le_mul_right _ (weight_pos r (x+y))
  rw [mul_assoc _ (weight (-r) _),weight_cancel,mul_one]
  refine (mul_le_mul_of_nonneg_left hv' (weight_pos (-r) x).le).trans_eq ?_
  change weight (-r) x * (2^(r/2) * weight r x * weight r y) = _
  rw [←mul_assoc,mul_left_comm,weight_cancel,mul_one]

end Weight


def liftWeight (r : ℝ) (g : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun y => Complex.ofReal (weight r y)) g

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma liftWeight_apply (r : ℝ) (g : 𝓢(E,ℂ)) (y : E) :
    liftWeight r g y = (weight r y : ℂ) * g y := by
  have h : HasTemperateGrowth (fun y : E => Complex.ofReal (weight r y)) := by
    unfold weight
    fun_prop
  rw [liftWeight,SchwartzMap.smulLeftCLM_apply_apply h,smul_eq_mul]

def majorant (r : ℝ) (φ : Cutoff E) (y : E) :=
  2^(r/2) * ‖liftWeight r (𝓕⁻ (asSchwartz φ)) y‖

lemma majorant_nonneg (r : ℝ) (φ : Cutoff E) (y : E) : 0 ≤ majorant r φ y := by
  unfold majorant
  positivity

lemma majorant_int (r : ℝ) (φ : Cutoff E) : Integrable (majorant r φ) :=
  (liftWeight r (𝓕⁻ (asSchwartz φ))).integrable.norm.const_mul (2^(r/2))

lemma majorant_meas (r : ℝ) (φ : Cutoff E) : Measurable (majorant r φ) :=
  measurable_const.mul (liftWeight r (𝓕⁻ (asSchwartz φ))).continuous.measurable.norm

lemma weighted_norm (r : ℝ) (f : E → ℂ) (x : E) :
    ‖weighted r f x‖ = weight (-r) x * ‖𝓕 f x‖ := by
  rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),weight]

lemma weighted_bound (hr : 0 ≤ r) (f : 𝓢(E,ℂ)) (x : E) :
    ‖weighted r f x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (𝓕 f) := by
  rw [weighted_norm]
  refine (mul_le_of_le_one_left (norm_nonneg _) (show weight (-r) x ≤ 1 from
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))).trans ?_
  rw [←SchwartzMap.fourier_coe]
  exact (𝓕 f).norm_le_seminorm ℂ x

lemma majorant_pointwise (hr : 0 ≤ r) (φ : Cutoff E) (f : 𝓢(E,ℂ)) (x : E) :
    ‖weighted r (φ.times f) x‖ ≤ ∫ y, majorant r φ y * ‖weighted r f (x+y)‖ := by
  rw [weighted_norm,convolution_formula]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (weight_pos _ _).le).trans ?_
  rw [←integral_const_mul]
  have hi := (majorant_int r φ).mul_bdd
    ((continuous_weighted f.integrable r).comp (continuous_const.add continuous_id)).norm.aestronglyMeasurable
    (ae_of_all _ fun y => (norm_norm _).le.trans (weighted_bound hr f (x+y)))
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (weight_pos _ _).le
    (norm_nonneg _)) hi (ae_of_all _ fun y => ?_)
  dsimp only
  rw [weighted_norm,majorant,liftWeight_apply,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_pos r y).le]
  refine (mul_le_mul_of_nonneg_right (weight_shift hr x y)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring


def size (r : ℝ) (φ : Cutoff E) := ∫ y, majorant r φ y

lemma size_nonneg (r : ℝ) (φ : Cutoff E) : 0 ≤ size r φ :=
  integral_nonneg (majorant_nonneg r φ)

theorem multiplier_norm (hr : 0 ≤ r) (φ : Cutoff E) {f : 𝓢(E,ℂ)}
    {u v : H^{-r}(E)} (hu : Represents f u) (hv : Represents (φ.times f) v) :
    ‖v‖ ≤ size r φ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (size_nonneg _ _) (norm_nonneg _))).mp
  rw [mul_pow,hu.norm_sq,hv.norm_sq]
  exact young_square (majorant_int r φ) (majorant_meas r φ) (majorant_nonneg r φ)
    hu.weighted_L2 (continuous_weighted hu.int r).measurable (weighted_bound hr f)
    (majorant_pointwise hr φ f)

end Multiplier
end NonlinearEW.Sobolev
