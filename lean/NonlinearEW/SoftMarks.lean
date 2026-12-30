import NonlinearEW.CellGeometric

/-!
# Exponential smoothing in the tail coordinate

For a positive mark z we use β z exp(-δ z^(-α)). This is a temporary
integrable weight. It leaves the law of the driving Poisson measure unchanged.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open Prekopa
variable {α β δ c x y : ℝ} {n : ℕ}

def soft (α β δ z : ℝ) := β * max z 0 * Real.exp (-(δ*z^(-α)))
def softWeight (α β δ z : ℝ) := ENNReal.ofReal (soft α β δ z)

@[fun_prop] theorem soft_meas (α β δ : ℝ) : Measurable (soft α β δ) := by
  unfold soft
  fun_prop

@[fun_prop] theorem softWeight_meas (α β δ : ℝ) : Measurable (softWeight α β δ) :=
  (soft_meas α β δ).ennreal_ofReal

@[simp] lemma soft_zero (α β δ : ℝ) : soft α β δ 0 = 0 := by simp [soft]

lemma soft_nn (hb : 0 ≤ β) (α δ z : ℝ) : 0 ≤ soft α β δ z := by unfold soft; positivity

lemma soft_bound (hb : 0 ≤ β) (hd : 0 ≤ δ) (α : ℝ) (hx : 0 ≤ x) :
    soft α β δ x ≤ β*x := by
  rw [soft,max_eq_left hx]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))

lemma soft_mono (ha : 0 < α) (hb : 0 ≤ β) (hd : 0 ≤ δ) :
    Monotone (soft α β δ) := by
  intro x y hxy
  rcases le_or_gt x 0 with h|h
  · simpa only [soft,max_eq_right h, mul_zero, zero_mul] using soft_nn hb α δ y
  unfold soft
  apply mul_le_mul (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) hb) _
    (Real.exp_pos _).le (by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h hxy (neg_nonpos.mpr ha.le)) hd))

lemma soft_cont (hx : 0 < x) (α β δ : ℝ) : ContinuousAt (soft α β δ) x := by
  unfold soft
  apply ContinuousAt.mul (continuousAt_const.mul
    (continuousAt_id.max continuousAt_const))
  exact (continuousAt_const.mul
    (continuousAt_id.rpow_const (Or.inl hx.ne'))).neg.rexp

def evalMark (α β δ : ℝ) (v : ℝ≥0∞) := soft α β δ v.toReal

@[fun_prop] theorem evalMark_meas (α β δ : ℝ) : Measurable (evalMark α β δ) :=
  (soft_meas α β δ).comp ENNReal.measurable_toReal

def logPeak (α β δ c x : ℝ) :=
  Real.log β + α⁻¹*(Real.log c-Real.log x) - (δ/c)*x

lemma peak_formula (ha : 0 < α) (hb : 0 < β) (hc : 0 < c) (hx : 0 < x) :
    evalMark α β δ (frechet α c x) = Real.exp (logPeak α β δ c x) := by
  have he : 0 < (c/x) ^ α⁻¹ := by positivity
  rw [evalMark, frechet, ENNReal.toReal_ofReal he.le, soft, max_eq_left he.le,
    Real.rpow_neg he.le, Real.rpow_inv_rpow (by positivity) ha.ne', inv_div, logPeak,
    Real.exp_sub, Real.exp_add, Real.exp_log hb, ← Real.log_div hc.ne' hx.ne',
    ← Real.log_rpow (by positivity : 0<c/x), Real.exp_log he, Real.exp_neg, div_eq_mul_inv]
  congr 3
  ring

lemma geometric_mark (ha : 0 < α) (hb : 0 ≤ β) (hc : 0 ≤ c) (δ : ℝ) (i : Fin n) :
    Geometric (fun x : Vec n => evalMark α β δ (frechet α c (x i))) := by
  rcases eq_or_lt_of_le hb with e|hb
  · simpa [← e, evalMark,soft] using Geometric.constant (n:=n) (c:=0) le_rfl
  rcases eq_or_lt_of_le hc with e|hc
  · simpa [← e, frechet, Real.zero_rpow (inv_ne_zero ha.ne'),evalMark] using
      Geometric.constant (n:=n) (c:=0) le_rfl
  have h (x : Vec n) (hx : x ∈ orthant n) :=
    peak_formula (δ:=δ) ha hb hc (mem_orthant.mp hx i)
  refine ⟨?_,fun _ _ => soft_nn hb.le _ _ _, ?_⟩
  · refine ContinuousOn.congr (f := fun x : Vec n => Real.exp (logPeak α β δ c (x i))) ?_ h
    unfold logPeak
    fun_prop (disch := intros; exact (mem_orthant.mp (by assumption) i).ne')
  · intro x hx y hy p q hp hq hw
    rw [h _ (convex_dom n hx hy hp.le hq.le hw), h _ hx, h _ hy,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
    have hl := strictConcaveOn_log_Ioi.concaveOn.2 (mem_orthant.mp hx i)
      (mem_orthant.mp hy i) hp.le hq.le hw
    simp only [logPeak,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hl ⊢
    linarith [mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ha.le),
      congrArg (fun z => z*(Real.log β+α⁻¹*Real.log c)) hw]

lemma softWeight_small (ha : 1 < α) (hb : 0 ≤ β) (hd : 0 < δ) (z : ℝ) :
    softWeight α β δ z ≤ ENNReal.ofReal (β/δ) * weight 1 0 1 z ^ (α+1) + weightTop β 1 z := by
  rcases le_or_gt z 0 with hz|hz
  · simp [softWeight,soft,max_eq_right hz]
  rcases le_or_gt z 1 with h|h
  · have hj : z ∈ Ioc (0:ℝ) 1 := ⟨hz,h⟩
    apply le_add_right
    rw [weight, indicator_of_mem hj, one_mul,
      ENNReal.ofReal_rpow_of_nonneg hz.le (by linarith),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ β/δ)]
    apply ENNReal.ofReal_le_ofReal
    rw [soft, max_eq_left hz.le, Real.exp_neg, Real.rpow_add hz, Real.rpow_one]
    have h1 := inv_anti₀ (by positivity : 0 < δ*z^(-α))
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ β*z by positivity)).trans
    rw [Real.rpow_neg hz.le,mul_inv, inv_inv]
    exact le_of_eq (by ring)
  · apply le_add_left
    rw [weightTop, indicator_of_mem (show z ∈ Ioi (1:ℝ) from h)]
    exact ENNReal.ofReal_le_ofReal (soft_bound hb hd.le _ hz.le)

theorem softWeight_finite (ha : 1 < α) (hb : 0 ≤ β) (hd : 0 < δ) :
    (∫⁻ z, softWeight α β δ z ∂levyMeasure α) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (lintegral_mono (softWeight_small ha hb hd))
  rw [lintegral_add_right _ (measurable_weightTop β 1),
    lintegral_weightTop ha hb zero_lt_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_weight_rpow_le (zero_le_one.trans ha.le) zero_le_one le_rfl
        (by linarith : α < α+1))), ENNReal.ofReal_ne_top⟩

theorem soft_integrable (ha : 1 < α) (hb : 0 ≤ β) (hd : 0 < δ) :
    Integrable (soft α β δ) (levyMeasure α) := by
  refine ⟨(soft_meas _ _ _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_def]
  simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (soft_nn hb _ _ _)]
  exact lt_top_iff_ne_top.mpr (softWeight_finite ha hb hd)

end NonlinearEW.Cells
