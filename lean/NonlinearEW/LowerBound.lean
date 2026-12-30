import NonlinearEW.Transfer
/-!
# A lower bound from two characteristic frequencies

For every coupling of a signed stable integral and a Gaussian of positive
variance we give an explicit first-moment lower bound. No restriction
on the stable scale or skewness is needed.
-/
open MeasureTheory ProbabilityTheory Filter StablePAM
open scoped NNReal Topology
noncomputable section
namespace NonlinearEW

theorem symbol_mul {α r : ℝ} (ha : 1 < α) (hb : α < 2) (hr : 0 < r) (u : ℝ) :
    symbol α (r*u) = ((r^α:ℝ):ℂ)*symbol α u := by
  rw [symbol_formula ha hb, symbol_formula ha hb, Complex.ofReal_cpow hr.le,
    show -(((↑(r*u):ℂ))*Complex.I) = (r:ℂ)*(-((u:ℂ)*Complex.I)) by push_cast; ring,
    Complex.mul_cpow]
  · ring
  · simp only [Complex.arg_ofReal_of_nonneg hr.le,zero_add,Set.mem_Ioc]
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩

def logMod {d : ℕ} (B : Test d) (α : ℝ) : ℝ :=
  ((B.mass α:ℂ) * symbol α 1 + (B.opposite.mass α:ℂ) * symbol α (-1)).re

theorem signedCF_norm_pos {d : ℕ} (B : Test d) {α u : ℝ} (ha : 1 < α) (hb : α < 2)
    (hu : 0 < u) :
    ‖signedCF B α u‖ = Real.exp (u^α * logMod B α) := by
  rw [signedCF, Complex.norm_exp, logMod, ← Complex.re_ofReal_mul]
  have sp : symbol α u = ((u^α:ℝ):ℂ)*symbol α 1 := by
    simpa only [mul_one] using symbol_mul ha hb hu 1
  have sn : symbol α (-u) = ((u^α:ℝ):ℂ)*symbol α (-1) := by
    simpa only [mul_neg_one] using symbol_mul ha hb hu (-1)
  rw [sp,sn]
  congr 2
  ring

theorem gaussian_abs (v : ℝ≥0) (u : ℝ) :
    ‖charFun (gaussianReal 0 v) u‖ = Real.exp (-(v:ℝ)*u^2/2) := by
  rw [charFun_gaussianReal,Complex.norm_exp]
  congr 1
  simp [Complex.div_ofNat_re, sq]
  ring

private lemma exp_tangent (x y : ℝ) : Real.exp y * (x-y) ≤ Real.exp x - Real.exp y := by
  have h := Real.add_one_le_exp (x-y)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos y)] at h
  linarith

theorem power_deficit {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    2*Real.log 2*(2-α) ≤ 4-(2:ℝ)^α := by
  have hr : (2:ℝ) ≤ (2:ℝ)^α := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.le
  have hx := Real.add_one_le_exp (Real.log 2 * (2-α))
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (by positivity : (0:ℝ)<2^α)] at hx
  have h4 : (2:ℝ)^(2:ℝ) = 4 := by norm_num
  rw [h4] at hx
  have h0 := mul_nonneg (sub_nonneg.mpr hr)
    (mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le (sub_nonneg.mpr hb.le))
  linarith


/-- A deterministic two-frequency inequality. The unknown exponent at
frequency one is arbitrary. -/
lemma two_frequency {D R a e : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a) (ha' : a ≤ 4)
    (he : 0 ≤ e) (h₁ : Real.exp (-D) - Real.exp R ≤ e)
    (h₂ : Real.exp (a*R) - Real.exp (-4*D) ≤ 2*e) :
    Real.exp (-4*D) * D * (4-a) ≤ 6*e := by
  have hd' := Real.exp_pos (-4*D)
  by_cases h : R < -4*D
  · have hx := exp_tangent (-D) (-4*D)
    have hy := Real.exp_le_exp.mpr h.le
    have hz := mul_nonneg (mul_nonneg hd'.le hd) ha
    linarith
  have hsmall : Real.exp (-4*D)*(-D-R) ≤ e := by
    rcases le_total R (-D) with hL | hL
    · have hl := Real.exp_le_exp.mpr (le_of_not_gt h)
      have hh := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hL)
      exact hh.trans ((exp_tangent (-D) R).trans h₁)
    · exact (mul_nonpos_of_nonneg_of_nonpos hd'.le (sub_nonpos.mpr hL)).trans he
  have hbig := (exp_tangent (a*R) (-4*D)).trans h₂
  have hu := (mul_le_mul_of_nonneg_left hsmall ha).trans (mul_le_mul_of_nonneg_right ha' he)
  linarith

def gaussianGap (v : ℝ≥0) : ℝ := Real.exp (-2*(v:ℝ)) * v * Real.log 2 / 6

theorem gaussianGap_pos {v : ℝ≥0} (hv : 0 < v) : 0 < gaussianGap v := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold gaussianGap
  positivity

theorem frequency_lower_bound {d : ℕ} (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2)
    (v : ℝ≥0) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ u : ℝ, ‖signedCF B α u - charFun (gaussianReal 0 v) u‖ ≤ |u| * e) :
    gaussianGap v * (2-α) ≤ e := by
  have h1 := (abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans (h 1))).2
  have h2 := (abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans (h 2))).1
  rw [signedCF_norm_pos B ha hb (by norm_num), gaussian_abs, Real.one_rpow] at h1
  rw [signedCF_norm_pos B ha hb (by norm_num), gaussian_abs] at h2
  norm_num at h1 h2
  have ha' : (2:ℝ)^α ≤ 4 := by
    have hx := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb.le
    norm_num at hx
    exact hx
  have hs : Real.exp (-(v:ℝ)/2) - Real.exp (logMod B α) ≤ e := by
    exact sub_le_iff_le_add.mpr h1
  have ht : Real.exp ((2:ℝ)^α * logMod B α) - Real.exp (-4*((v:ℝ)/2)) ≤ 2*e := by
    rw [show -4*((v:ℝ)/2) = -(v*4)/2 by ring]
    exact sub_le_iff_le_add.mpr h2
  rw [neg_div] at hs
  have hbound := two_frequency (by positivity : 0 ≤ (v:ℝ)/2)
    (by positivity : 0 ≤ (2:ℝ)^α) ha' he hs ht
  rw [show -4*((v:ℝ)/2) = -2*(v:ℝ) by ring] at hbound
  have hx := (mul_le_mul_of_nonneg_left (power_deficit ha hb)
    (show 0 ≤ Real.exp (-2*(v:ℝ))*((v:ℝ)/2) by positivity)).trans hbound
  unfold gaussianGap
  linarith

theorem every_coupling_lower_bound {d : ℕ} (B : Test d) {α : ℝ}
    (ha : 1 < α) (hb : α < 2) (v : ℝ≥0)
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X Y : S → ℝ} (hX : Measurable X) (hY : Measurable Y) (hi : Integrable (X-Y) P)
    (hCF : ∀ u, charFun (P.map X) u = signedCF B α u)
    (hGauss : P.map Y = gaussianReal 0 v) :
    gaussianGap v * (2-α) ≤ ∫ ω, |X ω-Y ω| ∂P := by
  apply frequency_lower_bound B ha hb v (integral_nonneg fun _ => abs_nonneg _)
  intro u
  rw [← hCF, ← hGauss]
  exact characteristic_distance hX hY hi u

end NonlinearEW
