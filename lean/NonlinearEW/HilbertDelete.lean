import NonlinearEW.HilbertExcess

/-!
# Deleting large jumps in a spatial moment

The full solution dominates the damped small-mark solution pathwise.
Superadditivity of powers turns the *excess* moment bound into a bound
for their difference, without a loss of exponent by interpolation.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sobolev.High
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}

lemma damped_difference {x y c : ℝ} (he : 1 ≤ e) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : Real.exp (-c) * y ≤ x) :
    y^e + |x-y|^e ≤ x^e + (1+e)*c * y^e := by
  have he₀ := zero_le_one.trans he
  rcases le_total y x with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply (Real.add_rpow_le_rpow_add hy (sub_nonneg.mpr hxy) he).trans
    rw [add_sub_cancel]
    exact le_add_of_nonneg_right (by positivity)
  have hh : 0 ≤ 1 - Real.exp (-c) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h₁ : |x-y|^e ≤ c*y^e := by
    have hd : |x-y| ≤ (1-Real.exp (-c))*y := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith
    apply (Real.rpow_le_rpow (abs_nonneg _) hd he₀).trans
    rw [Real.mul_rpow hh hy]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_self_of_le_one hh (by linarith [Real.exp_pos (-c)]) he).trans
        (by linarith [Real.add_one_le_exp (-c)])) (by positivity)
  have h₂ : (1-c*e)*y^e ≤ x^e := by
    apply le_trans _ (Real.rpow_le_rpow (by positivity) h he₀)
    rw [Real.mul_rpow (Real.exp_pos _).le hy,← Real.exp_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-c*e)]) (by positivity)
  linarith

lemma damped_difference_enorm {x y : ℝ≥0∞} {c : ℝ} (he : 1 ≤ e) (hx : x ≠ ∞)
    (hy : y ≠ ∞) (hc : 0 ≤ c) (h : ENNReal.ofReal (Real.exp (-c)) * y ≤ x) :
    y^e + ‖x.toReal-y.toReal‖ₑ^e ≤ x^e + ENNReal.ofReal ((1+e)*c) * y^e := by
  have he₀ := zero_le_one.trans he
  have hr := ENNReal.toReal_mono hx h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hh := ENNReal.ofReal_le_ofReal (damped_difference he ENNReal.toReal_nonneg hc hr)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity)
    (by positivity),ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg he₀,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg he₀,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) he₀,ENNReal.ofReal_toReal hx,
    ENNReal.ofReal_toReal hy] at hh
  rw [Real.eNorm_eq_ofReal_abs]
  exact hh

def deletion (α β e T : ℝ) :=
  largeMoment α β e * budget e T + (1+e) * (massTop α β (cutHeight β) * T) * 4

/-- Pointwise spatial moment of the error from deleting all jumps above
the coupling-dependent cutoff. Uniform in the lower cutoff. -/
theorem remove_high_power (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ cutHeight β)
    (hp : α < p) (hp2 : p < 2) (he : 1 < e) (heα : e < α)
    (hc : cost α β p T ≤ 1/4)
    (hs : 8 * smallMoment α β p * Real.Gamma (2-p) ≤ 1)
    (hl : largeMoment α β e * budget e T ≤ 4)
    (x : Space 2) (hT : 0 ≤ T) :
    (∫⁻ ω, ‖(Profile.flat.top α β a (N ω) (T,x)).toReal -
      (Profile.flat.band α β a (N ω) (T,x)).toReal‖ₑ^e ∂P) ≤
        ENNReal.ofReal (deletion α β e T) := by
  let u := fun ω => Profile.flat.top α β a (N ω) (T,x)
  let v := fun ω => Profile.flat.band α β a (N ω) (T,x)
  let c := massTop α β (cutHeight β) * T
  have hmc : 0 ≤ c := mul_nonneg (massTop_nonneg hα hβ (height_pos _)) hT
  have he₀ := zero_lt_one.trans he
  have hm : Measurable v := by
    have h := (Profile.flat.band_meas (α:=α) (β:=β) (a:=a) (N:=N)).comp
      (show Measurable (fun ω : Ω => ((T,x),ω)) by fun_prop)
    exact h
  have hm' : Measurable u := by
    have h := (Profile.flat.top_meas (α:=α) (β:=β) (a:=a) (N:=N)).comp
      (show Measurable (fun ω : Ω => ((T,x),ω)) by fun_prop)
    exact h
  have hv : (∫⁻ ω, v ω ^ e ∂P) ≤ 4 :=
    band_pow hN hα hβ ha hb hp hp2 he₀ (heα.trans hp) hc (T,x) hT le_rfl
  have hu : (∫⁻ ω, u ω ^ e ∂P) ≤ (∫⁻ ω, v ω ^ e ∂P) +
      ENNReal.ofReal (largeMoment α β e * budget e T) :=
    top_excess hN hα hβ ha hb hp hp2 he heα hc hs hl (T,x) hT le_rfl
  apply ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (by norm_num) hv)
  rw [← lintegral_add_left (hm.pow_const e)]
  apply le_trans (b := ∫⁻ ω, u ω ^ e + ENNReal.ofReal ((1+e)*c) * v ω ^ e ∂P)
  · apply lintegral_mono_ae
    filter_upwards [top_finite Profile.flat hN hα hβ ha (T,x) hT,
      band_finite Profile.flat hN hα hβ ha hb (T,x) hT] with ω hω hω'
    exact damped_difference_enorm he.le hω.ne hω'.ne hmc
      (cutoffSolTop_ge (α:=α) (β:=β) (a:=a) (b:=cutHeight β) (N ω) T x)
  · rw [lintegral_add_left (hm'.pow_const e),lintegral_const_mul _ (hm.pow_const e)]
    apply (add_le_add hu (mul_le_mul' le_rfl hv)).trans_eq
    have h₁ := mul_nonneg (large_nn hα hβ heα)
      (budget_nonneg he₀ (heα.trans (hp.trans hp2)) hT)
    have h₂ : 0 ≤ (1+e)*c := by positivity
    rw [deletion,ENNReal.ofReal_add h₁ (mul_nonneg h₂ (by norm_num)),
      ENNReal.ofReal_mul h₂,ENNReal.ofReal_ofNat,add_assoc]

end NonlinearEW.Sobolev.High
