import NonlinearEW.LowerBound

/-! The compensated Lévy exponent after subtracting the variance on (0,1].
The remaining integrand has a common integrable majorant up to α = 2. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction.Linear

def jump (x w : ℝ) : ℂ :=
  Complex.exp ((↑(x*w):ℂ) * Complex.I) - 1 - ↑(x*w) * Complex.I

def remainder (x w : ℝ) : ℂ :=
  jump x w + if w ≤ 1 then (↑(x*w):ℂ)^2/2 else 0

def density (a x w : ℝ) : ℂ := (↑(w ^ (-1-a)):ℂ) * remainder x w

def kernel (a x : ℝ) : ℂ := ∫ w in Ioi (0:ℝ), density a x w

def envelope (w : ℝ) : ℝ := if w ≤ 1 then 1 else w ^ (-3/2:ℝ)

def factor (x : ℝ) := |x| * (|x|^2 * Real.exp |x| + 3)

lemma factor_nonneg (x : ℝ) : 0 ≤ factor x := by unfold factor; positivity

lemma measurable_density (a : ℝ) : Measurable (Function.uncurry (density a)) := by
  have h : Measurable (fun p : ℝ × ℝ => (↑(p.1*p.2):ℂ)) := by fun_prop
  have h' := h.mul_const Complex.I
  exact (show Measurable (fun p : ℝ × ℝ => (↑(p.2 ^ (-1-a)):ℂ)) by fun_prop).mul
    ((((Complex.continuous_exp.measurable.comp h').sub_const 1).sub h').add
      (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      ((h.pow_const (2:ℕ)).div_const 2) measurable_const))

lemma measurable_density_at (a x : ℝ) : Measurable (density a x) :=
  by
    have h := (measurable_density a).comp (measurable_const.prodMk measurable_id :
      Measurable fun w : ℝ => (x,w))
    rw [show density a x = Function.uncurry (density a) ∘ (fun w : ℝ => (x,w)) from rfl]
    exact h

lemma measurable_kernel (a : ℝ) : Measurable (kernel a) :=
  ((measurable_density a).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))).measurable

lemma envelope_integrable : IntegrableOn envelope (Ioi (0:ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · refine (integrableOn_const (μ:=volume) (C:=(1:ℝ)) (by simp)).congr_fun ?_ measurableSet_Ioc
    intro w hw
    simp only [envelope,ite_eq_left hw.2]
  · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) zero_lt_one).congr_fun
      ?_ measurableSet_Ioi
    intro w hw
    simp only [envelope,ite_eq_right (not_le.mpr (show 1 < w from hw))]

variable {a w : ℝ}

lemma jump_bound (x : ℝ) (hw : 0 < w) : ‖jump x w‖ ≤ 3 * |x| * w := by
  let z := (↑(x*w):ℂ)*Complex.I
  have hn : ‖z‖ = |x| * w := by simp [z,abs_of_pos hw]
  have he : ‖Complex.exp z - 1‖ ≤ 2*‖z‖ := by
    rcases le_total ‖z‖ 1 with h|h
    · exact Complex.norm_exp_sub_one_le h
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I,norm_one]
    linarith
  change ‖Complex.exp z - 1 - z‖ ≤ _
  exact (norm_sub_le _ _).trans (by linarith)

lemma remainder_bound (x : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    ‖remainder x w‖ ≤ |x|^3 * Real.exp |x| * w^3 := by
  let z := (↑(x*w):ℂ)*Complex.I
  have hn : ‖z‖ = |x| * w := by simp [z,abs_of_pos hw]
  have he : remainder x w =
      Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / ↑m.factorial := by
    simp only [remainder,jump,ite_eq_left hw',Finset.sum_range_succ,z,Finset.sum_range_zero]
    norm_num [Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [he]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans ?_
  rw [hn,mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (abs_nonneg _) hw')) (by positivity)) (by positivity)

lemma density_bound (ha : 3/2 ≤ a) (hb : a ≤ 2) (x : ℝ) (hw : 0 < w) :
    ‖density a x w‖ ≤ factor x * envelope w := by
  rw [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hw.le _)]
  rcases le_or_gt w 1 with hl|hl
  · have hp : w ^ (-1-a) * w^3 ≤ (1:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hw]
      exact Real.rpow_le_one hw.le hl (by push_cast; linarith)
    rw [envelope,ite_eq_left hl,mul_one]
    refine (mul_le_mul_of_nonneg_left (remainder_bound x hw hl) (by positivity)).trans ?_
    calc
      _ = |x|^3*Real.exp |x| * (w^(-1-a)*w^3) := by ring
      _ ≤ |x|^3*Real.exp |x| := mul_le_of_le_one_right (by positivity) hp
      _ ≤ factor x := by unfold factor; nlinarith [abs_nonneg x]
  rw [remainder,ite_eq_right (not_le.mpr hl),add_zero,envelope,ite_eq_right (not_le.mpr hl)]
  refine (mul_le_mul_of_nonneg_left (jump_bound x hw) (by positivity)).trans ?_
  have hp : w ^ (-1-a) * w ≤ w ^ (-3/2:ℝ) := by
    rw [← Real.rpow_add_one hw.ne']
    exact Real.rpow_le_rpow_of_exponent_le hl.le (by linarith)
  rw [mul_left_comm]
  have hf : 3 * |x| ≤ factor x := by
    unfold factor
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos |x|).le]
  exact mul_le_mul hf hp (by positivity) (factor_nonneg _)

lemma density_integrable (ha : 3/2 ≤ a) (hb : a ≤ 2) (x : ℝ) :
    IntegrableOn (density a x) (Ioi (0:ℝ)) := by
  have hm : Measurable (density a x) :=
    measurable_density_at a x
  exact (envelope_integrable.integrable.const_mul (factor x)).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => density_bound ha hb x)

lemma kernel_bound (ha : 3/2 ≤ a) (hb : a ≤ 2) (x : ℝ) :
    ‖kernel a x‖ ≤ factor x * ∫ w in Ioi (0:ℝ), envelope w := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (envelope_integrable.integrable.const_mul (factor x))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => density_bound ha hb x)

lemma tendsto_kernel {α : ℕ → ℝ} (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) (x : ℝ) :
    Tendsto (fun n => kernel (α n) x) atTop (𝓝 (kernel 2 x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun w => factor x * envelope w)
  · exact Eventually.of_forall fun n =>
      (show Measurable (density (α n) x) from
        measurable_density_at _ x).aestronglyMeasurable
  · filter_upwards [h.eventually_const_lt (by norm_num : (3/2:ℝ) < 2)] with n hn
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ => density_bound hn.le (hb n).le x
  · exact envelope_integrable.integrable.const_mul _
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
  exact (tendsto_const_nhds.rpow (h.const_sub (-1)) (Or.inl (show 0 < w from hw).ne')).ofReal.mul_const _

end NonlinearEW.Sharp.Correction.Linear
