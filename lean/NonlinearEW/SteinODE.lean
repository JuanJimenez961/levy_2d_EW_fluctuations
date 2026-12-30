import NonlinearEW.GaussianTail

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

theorem lip (hf : LipschitzWith 1 f) (x y : ℝ) :
    |f x-f y| ≤ |x-y| := by simpa [Real.dist_eq] using hf.dist_le_mul x y

theorem growth (hf : LipschitzWith 1 f) (x : ℝ) :
    |f x| ≤ |x|+|f 0| := by
  have h := lip hf x 0
  rw [sub_zero] at h
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (f x) (f 0)).trans h)

theorem lip_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hf : LipschitzWith 1 f) (hX : Integrable X P) :
    Integrable (fun ω => f (X ω)) P := by
  refine (hX.abs.add (integrable_const |f 0|)).mono'
    (hf.continuous.comp_aestronglyMeasurable hX.1) (ae_of_all _ fun ω => ?_)
  exact growth hf (X ω)

theorem weighted (hv : 0<v) (hf : LipschitzWith 1 f) :
    Integrable (fun t => ρ v t * f t) :=
  weighted_integrable hv (lip_int hf (gaussian_int v))

def primitive (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, ρ v t * f t

def sol (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) := primitive v f x / (v * ρ v x)

def slope (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) := (x * sol v f x + f x) / v

theorem primitive_deriv (hv : 0<v) (hf : LipschitzWith 1 f) (x : ℝ) :
    HasDerivAt (primitive v f) (ρ v x * f x) x := by
  have hh := weighted hv hf
  have he : primitive v f = fun y => (∫ t in (0:ℝ)..y, ρ v t * f t) + primitive v f 0 := by
    ext y
    unfold primitive
    rw [← intervalIntegral.integral_Iic_sub_Iic hh.integrableOn hh.integrableOn,
      sub_add_cancel]
  have hc : Continuous (fun t => ρ v t * f t) :=
    (continuous_iff_continuousAt.mpr fun t => (density_deriv hv t).continuousAt).mul
      hf.continuous
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hh.intervalIntegrable
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem sol_deriv (hv : 0<v) (hf : LipschitzWith 1 f) (x : ℝ) :
    HasDerivAt (sol v f) (slope v f x) x := by
  have hv' : 0 < (v:ℝ) := hv
  have hρ := pos hv x
  unfold slope sol
  convert! (primitive_deriv hv hf x).div ((density_deriv hv x).const_mul (v:ℝ))
    (mul_pos hv' hρ).ne' using 1
  field_simp
  ring

theorem sol_eq (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ x, f x ∂gaussianReal 0 v = 0) (x : ℝ) :
    sol v f x = -(∫ t in Ioi x, ρ v t * f t) / (v * ρ v x) := by
  have hw := weighted hv hf
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := x) hw.integrableOn hw.integrableOn
  rw [integral_gaussianReal_eq_integral_smul hv.ne'] at hc
  rw [sol,primitive,eq_neg_of_add_eq_zero_left (hh.trans hc)]

theorem sol_neg (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) :
    sol v f (-x) = (∫ t in Ioi x, ρ v t * f (-t)) / (v * ρ v x) := by
  rw [sol,primitive,even,← integral_comp_neg_Ioi x (fun t => ρ v t * f t)]
  simp_rw [even]

theorem oscillation (hf : LipschitzWith 1 f) (hx : 1≤x) {t : ℝ} (ht : x≤t) :
    |f x*t-x*f t| ≤ (2+|f 0|)*x*(t-x) := by
  have hx' : 0≤x := by linarith
  have ha := growth hf x
  rw [abs_of_nonneg hx'] at ha
  have hl := lip hf t x
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hl
  rw [show f x*t-x*f t=f x*(t-x) + x*(f x-f t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx',abs_sub_comm (f x) (f t),abs_of_nonneg (sub_nonneg.mpr ht)]
  refine (add_le_add (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left hl hx')).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (abs_nonneg (f 0))) (sub_nonneg.mpr ht)]

theorem right_tail (hv : 0<v) (hf : LipschitzWith 1 f) (hx : 1≤x) :
    x * |(x * (-(∫ t in Ioi x, ρ v t*f t) / (v * ρ v x)) + f x) / v| ≤ 2+|f 0| := by
  have hx' : 0<x := by linarith
  have hv' : 0 < (v:ℝ) := hv
  have hρ := pos hv x
  let D := fun t => f x * (ρ v t*t) - x * (ρ v t * f t)
  have hl := (first_moment hv).const_mul (f x)
  have hr := (weighted hv hf).const_mul x
  have hi : Integrable D := hl.sub hr
  have ib : |∫ t in Ioi x, D t| ≤
      (2+|f 0|)*x * (∫ t in Ioi x, ρ v t*(t-x)) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs.integrableOn
      ((excess_int hv x).const_mul _).integrableOn measurableSet_Ioi ?_)
    intro t ht
    change |D t| ≤ _
    rw [show D t = ρ v t * (f x*t-x*f t) by unfold D; ring,
      abs_mul, abs_of_pos (pos hv t)]
    refine (mul_le_mul_of_nonneg_left (oscillation hf hx ht.out.le) (pos hv t).le).trans_eq ?_
    ring
  have H : x*|∫ t in Ioi x, D t| ≤ (2+|f 0|)*((v:ℝ)^2*ρ v x) := by
    refine (mul_le_mul_of_nonneg_left ib hx'.le).trans ?_
    convert! mul_le_mul_of_nonneg_left (excess_bound hv hx'.le)
      (show 0≤2+|f 0| by positivity) using 1
    ring
  rw [show (x * (-(∫ t in Ioi x, ρ v t*f t) / (v * ρ v x)) + f x) / v =
      (∫ t in Ioi x, D t) / ((v:ℝ)^2*ρ v x) by
    unfold D
    rw [integral_sub hl.integrableOn hr.integrableOn,integral_const_mul,
      integral_const_mul,truncated_first hv]
    field_simp
    ring, abs_div, abs_of_pos (show (0:ℝ)<(v:ℝ)^2*ρ v x by positivity),← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr H

theorem large_slope (hv : 0<v) (hf : LipschitzWith 1 f)
    (hc : ∫ t, f t ∂gaussianReal 0 v = 0) (hx : 1 ≤ |x|) :
    |x| * |slope v f x| ≤ 2+|f 0| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [slope,sol_eq hv hf hc]
    exact right_tail hv hf hx
  rw [abs_of_nonpos h] at hx ⊢
  have hl : LipschitzWith 1 (fun t => f (-t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [dist_neg_neg] using hf.dist_le_mul (-y) (-z)
  have he := right_tail hv hl hx
  simp only [neg_zero, neg_neg,neg_div,neg_mul_neg] at he
  rw [slope,← neg_neg x,sol_neg v f (-x)]
  simpa only [neg_neg] using he
end Stein
end NonlinearEW
