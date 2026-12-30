import NonlinearEW.OrderedInterpolate

/-!
# Exponential approximation in the intermediate norms
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {p r τ ρ a b c d R : ℝ}

omit [IsProbabilityMeasure P] in
lemma difference_moment (mx : Measurable X)
    (hr : 1 < r) (hr' : r ≤ 2) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal b)
    (hy : (∫⁻ ω, ‖Y ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal c) :
    (∫⁻ ω, ‖X ω - Y ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (2 * (b+c)) := by
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add hb hc]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hx hy))
  rw [← lintegral_add_left (mx.eNorm.pow_const r),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun ω => ?_
  refine (ENNReal.rpow_le_rpow eNorm_sub_le (zero_le_one.trans hr.le)).trans
    ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr.le).trans (mul_le_mul' ?_ le_rfl))
  simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (by linarith : r-1 ≤ 1)

lemma moment_of_square (hm : MemLp Y 2 P) (hr : 0 ≤ r) (hr' : r ≤ 2) (hc : 0 ≤ c)
    (hy : (∫ ω, Y ω ^ 2 ∂P) ≤ c) :
    (∫⁻ ω, ‖Y ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (1+c) := by
  have he := ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)
  have hu : (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂P) = 1 := by simp
  rw [ENNReal.ofReal_add zero_le_one hc,ENNReal.ofReal_one]
  refine le_trans ?_ (add_le_add hu.le (he.symm.trans_le (ENNReal.ofReal_le_ofReal hy)))
  rw [← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω => ?_
  rw [← Real.eNorm_eq_ofReal (sq_nonneg _),eNorm_pow,← ENNReal.rpow_two]
  rcases le_total ‖Y ω‖ₑ 1 with h|h
  · exact (ENNReal.rpow_le_one h hr).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hr').trans le_add_self

theorem approximant_exp_norm (mx : Measurable X) (my : Measurable Y)
    (hy : MemLp Y 2 P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hρ : 0 < ρ) (ht : 0 < τ) (hp : 1 < p) (hr : p < r) (hr' : r ≤ 2)
    (h₁ : (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂P) ≤ ENNReal.ofReal (a * Real.exp (-ρ/τ)))
    (h₂ : (∫⁻ ω, ‖X ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal b)
    (h₃ : (∫ ω, Y ω ^ 2 ∂P) ≤ c) :
    eLpNorm (X - Y) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((a+2*(b+(1+c)))^(1/p) * expError ρ τ p r) := by
  have hr₀ := hp.trans hr
  have hi := difference_moment mx hr₀ hr' hb (by positivity)
    h₂ (moment_of_square hy (zero_le_one.trans hr₀.le) hr' hc h₃)
  refine exp_norm (mx.sub my) ha (by positivity) hρ ht hp hr hr' ?_ hi
  simpa only [Pi.sub_apply,eNorm_sub_rev (X _) (Y _)] using h₁

lemma Estimate.second_upper {u : ℝ} {err var : ℝ≥0∞}
    (h : Estimate P Y X u err var)
    (ha : var ≤ ENNReal.ofReal a) (ha' : 0 ≤ a) (hu : |u| ≤ b) :
    (∫ ω, Y ω ^ 2 ∂P) ≤ a+b^2 :=
  ((h.mono le_rfl ha).second ha').trans
    (add_le_add_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2) _)

end NonlinearEW.Ordered
