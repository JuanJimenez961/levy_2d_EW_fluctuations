import NonlinearEW.CorrectionLinearSymbol

/-! Integration of the scalar correction for a bounded signed kernel.
The limit constant is an absolutely convergent integral in space, time and size. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction.Linear

variable {d : ℕ} {M a : ℝ}
variable (B : Test d)

/-- The continuous exponent of the characteristic function at frequency u. -/
def exponent (a u : ℝ) :=
  (B.mass a : ℂ)*symbol a u + (B.opposite.mass a : ℂ)*symbol a (-u)

def integrated (a : ℝ) := ∫ q, kernel a (B.val q)

def coefficient := ∫ q, ∫ w in Ioi (0:ℝ),
  (Real.cos (B.val q*w) - 1 + if w ≤ 1 then (B.val q*w)^2/2 else 0) / w^3

lemma envelope_nonneg :
    0 ≤ ∫ w in Ioi (0:ℝ), envelope w := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
  have h : 0 < w := hw
  unfold envelope
  split <;> positivity

def majorant (M : ℝ) (q : SpaceTime d) :=
  |B.val q| * ((M^2 * Real.exp M + 3) * ∫ w in Ioi (0:ℝ), envelope w)

lemma majorant_integrable (M : ℝ) : Integrable (majorant B M) := B.int.abs.mul_const _

variable (hB : ∀ q, |B.val q| ≤ M)
include hB

lemma kernel_majorized (ha : 3/2 ≤ a) (hb : a ≤ 2) (q : SpaceTime d) :
    ‖kernel a (B.val q)‖ ≤ majorant B M q := by
  refine (kernel_bound ha hb (B.val q)).trans ?_
  have hm := (abs_nonneg (B.val q)).trans (hB q)
  rw [factor,majorant,← mul_assoc]
  have he := envelope_nonneg
  gcongr <;> exact hB q

lemma kernel_integrable (ha : 3/2 ≤ a) (hb : a ≤ 2) :
    Integrable (fun q => kernel a (B.val q)) :=
  (majorant_integrable B M).mono' ((measurable_kernel a).comp B.meas).aestronglyMeasurable
    (ae_of_all _ (kernel_majorized B hB ha hb))

lemma tendsto_integrated {α : ℕ → ℝ} (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => integrated B (α n)) atTop (𝓝 (integrated B 2)) := by
  apply tendsto_integral_filter_of_dominated_convergence (majorant B M)
  · exact Eventually.of_forall fun n =>
      ((measurable_kernel (α n)).comp B.meas).aestronglyMeasurable
  · filter_upwards [h.eventually_const_lt (by norm_num : (3/2:ℝ) < 2)] with n hn
    exact ae_of_all _ (kernel_majorized B hB hn.le (hb n).le)
  · exact majorant_integrable B M
  exact ae_of_all _ fun q => tendsto_kernel hb h (B.val q)

omit hB in
lemma density_re (x : ℝ) {w : ℝ} (hw : 0 < w) :
    (density 2 x w).re =
      (Real.cos (x*w) - 1 + if w ≤ 1 then (x*w)^2/2 else 0) / w^3 := by
  have he : w ^ (-1-(2:ℝ)) = (w^3)⁻¹ := by
    rw [show (-1-(2:ℝ)) = -(↑(3:ℕ):ℝ) by norm_num,Real.rpow_neg hw.le,Real.rpow_natCast]
  rw [density,he,Complex.re_ofReal_mul,div_eq_inv_mul]
  congr 1
  rw [remainder,jump,Complex.add_re,Complex.sub_re,Complex.sub_re,
    Complex.exp_ofReal_mul_I_re,Complex.one_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,sub_zero]
  split
  · rw [← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.ofReal_re]
  rfl

theorem integrated_re : (integrated B 2).re = coefficient B := by
  have hi := kernel_integrable B hB (by norm_num : (3/2:ℝ) ≤ 2) le_rfl
  unfold integrated coefficient
  refine (integral_re hi).symm.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have hj := (density_integrable (by norm_num : (3/2:ℝ) ≤ 2) le_rfl (B.val q)).integrable
  refine (integral_re hj).symm.trans ?_
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hw => density_re _ hw

omit hB in
lemma symbol_parts (ha : 1 < a) (hb : a < 2) (q : SpaceTime d) :
    symbol a (B.val q) =
      (↑(B.part q ^ a):ℂ) * symbol a 1 + (↑(B.opposite.part q ^ a):ℂ) * symbol a (-1) := by
  have hz : (↑((0:ℝ) ^ a):ℂ) = 0 := by
    rw [Real.zero_rpow (zero_lt_one.trans ha).ne',Complex.ofReal_zero]
  simp only [Test.part,Test.opposite]
  rcases lt_trichotomy (B.val q) 0 with h|h|h
  · rw [max_eq_right h.le,max_eq_left (neg_nonneg.mpr h.le),hz,zero_mul,zero_add]
    simpa only [mul_neg_one,neg_neg] using symbol_mul ha hb (neg_pos.mpr h) (-1)
  · rw [h,neg_zero,max_self,hz,zero_mul,zero_mul,add_zero,symbol_integral ha hb]
    simp
  rw [max_eq_left h.le,max_eq_right (neg_nonpos.mpr h.le),hz,zero_mul,add_zero]
  simpa only [mul_one] using symbol_mul ha hb h 1

omit hB in
lemma exponent_one (ha : 1 < a) (hb : a < 2) :
    exponent B a 1 = ∫ q, symbol a (B.val q) := by
  simp_rw [symbol_parts B ha hb]
  have hi (D : Test d) : Integrable (fun q => (↑(D.part q ^ a):ℂ)) :=
    (D.int_part_pow ha.le hb.le).ofReal
  rw [integral_add ((hi B).mul_const (symbol a 1))
      ((hi B.opposite).mul_const (symbol a (-1))),
    integral_mul_const,integral_mul_const,integral_complex_ofReal,integral_complex_ofReal]
  rfl

theorem exponent_correction (ha : 3/2 ≤ a) (hb : a < 2) :
    exponent B a 1 = ((2:ℂ) - a) * integrated B a - (B.variance:ℝ)/2 := by
  rw [exponent_one B (by linarith) hb]
  simp_rw [symbol_correction ha hb,← Complex.ofReal_pow]
  have hi : Integrable (fun q => (↑((B.val q)^2):ℂ)) := B.sq.ofReal
  rw [integral_sub ((kernel_integrable B hB ha hb.le).const_mul ((2:ℂ)-a))
    (hi.div_const (2:ℂ)),integral_const_mul,integral_div,integral_complex_ofReal]
  rfl

omit hB in
lemma exponent_scale (ha : 1 < a) (hb : a < 2) {u : ℝ} (hu : 0 < u) :
    exponent B a u = (↑(u^a):ℂ) * exponent B a 1 := by
  have hp : symbol a u = (↑(u^a):ℂ) * symbol a 1 := by
    simpa only [mul_one] using symbol_mul ha hb hu 1
  have hn : symbol a (-u) = (↑(u^a):ℂ) * symbol a (-1) := by
    simpa only [mul_neg_one] using symbol_mul ha hb hu (-1)
  rw [exponent,hp,hn,exponent]
  ring

end NonlinearEW.Sharp.Correction.Linear
