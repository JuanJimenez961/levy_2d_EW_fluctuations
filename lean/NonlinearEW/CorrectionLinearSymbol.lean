import NonlinearEW.CorrectionLinearJump

/-! The Gaussian term appears by integrating the quadratic part on (0,1].
The frequency correction follows from homogeneity of the signed stable exponent. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction.Linear

variable {a w : ℝ}

def quadratic (a : ℝ) := (Ioc (0:ℝ) 1).indicator (fun w => (↑(w^(1-a)):ℂ))

lemma quadratic_integrable (hb : a < 2) :
    IntegrableOn (quadratic a) (Ioi 0) := by
  have h : IntegrableOn (fun w : ℝ => w^(1-a)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr
    (h.integrable.ofReal (𝕜:=ℂ))).integrableOn

lemma quadratic_integral (hb : a < 2) :
    (∫ w in Ioi (0:ℝ), quadratic a w) = ((2:ℂ)-a)⁻¹ := by
  rw [quadratic,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioi_self),
    integral_complex_ofReal,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)),Real.one_rpow,Real.zero_rpow (by linarith : 1-a+1 ≠ 0),
    sub_zero,show 1-a+1 = 2-a by ring,one_div]
  push_cast
  rfl

lemma jump_density (a x : ℝ) (hw : 0 < w) :
    (↑(w^(-1-a)):ℂ) * jump x w =
      density a x w - (x:ℂ)^2/2 * quadratic a w := by
  have he : (↑(w ^ (-1-a)):ℂ) * (w:ℂ)^2 = ↑(w ^ (1-a)) := by
    have h : w^(-1-a) * w^2 = w^(1-a) := by
      rw [← Real.rpow_two,← Real.rpow_add hw]
      congr 1
      ring
    exact_mod_cast h
  rw [density,remainder,quadratic]
  rcases le_or_gt w 1 with hl|hl
  · rw [Set.indicator_of_mem (show w ∈ Ioc 0 1 from ⟨hw,hl⟩),ite_eq_left hl,← he,
      Complex.ofReal_mul]
    ring
  rw [Set.indicator_of_notMem (show w ∉ Ioc 0 1 from fun h => hl.not_ge h.2),
    ite_eq_right hl.not_ge,add_zero,mul_zero,sub_zero]

lemma symbol_density (ha : 1 < a) (hb : a < 2) (x : ℝ) :
    symbol a x = ((2:ℂ)-a) *
      ∫ w in Ioi (0:ℝ), (↑(w^(-1-a)):ℂ) * jump x w := by
  have hd : Measurable (fun w : ℝ => ENNReal.ofReal (a*w^(-1-a))) := by fun_prop
  have he : (∫ w, jump x w ∂levyMeasure a) =
      (a:ℂ) * ∫ w in Ioi (0:ℝ), (↑(w^(-1-a)):ℂ) * jump x w := by
    rw [levyMeasure,integral_withDensity_eq_integral_toReal_smul hd
      (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    have h : 0 < w := hw
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (zero_lt_one.trans ha).le (Real.rpow_nonneg h.le _)),
      Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  rw [symbol_integral ha hb]
  change (↑((2-a)/a):ℂ) * (∫ w, jump x w ∂levyMeasure a) = _
  rw [he,← mul_assoc,Complex.ofReal_div,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ha).ne')]
  push_cast
  rfl

theorem symbol_correction (ha : 3/2 ≤ a) (hb : a < 2) (x : ℝ) :
    symbol a x = ((2:ℂ)-a) * kernel a x - (x:ℂ)^2/2 := by
  rw [symbol_density (by linarith) hb]
  have hd : (∫ w in Ioi (0:ℝ), (↑(w^(-1-a)):ℂ) * jump x w) =
      ∫ w in Ioi (0:ℝ), density a x w - (x:ℂ)^2/2 * quadratic a w :=
    setIntegral_congr_fun measurableSet_Ioi (fun w hw => jump_density a x hw)
  rw [hd,integral_sub (density_integrable ha hb.le x)
    ((quadratic_integrable hb).integrable.const_mul _),integral_const_mul,
    quadratic_integral hb, kernel]
  have hp : (2:ℂ) - a ≠ 0 := by exact_mod_cast (sub_pos.mpr hb).ne'
  field_simp

end NonlinearEW.Sharp.Correction.Linear
