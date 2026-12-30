import NonlinearEW.CorrectionLinearIntegral

/-! Changing the frequency and exponentiating the first correction.
In particular the imaginary part has a finite first-order limit. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction.Linear

variable {d : ℕ} {M u : ℝ} {α : ℕ → ℝ}
variable (B : Test d)

def gaussianExponent (u : ℝ) : ℝ := -u^2*(B.variance:ℝ)/2

def shift (u : ℝ) : ℂ :=
  integrated B 2 + (↑((B.variance:ℝ)/2 * Real.log u):ℂ)

lemma power_slope (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) (hu : 0 < u) :
    Tendsto (fun n => (u^2-u^(α n))/(2-α n)) atTop (𝓝 (u^2*Real.log u)) := by
  have hp : Tendsto α atTop (𝓝[≠] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => (hb n).ne⟩
  have hd := (hasDerivAt_id (2:ℝ)).const_rpow hu
  have hs := hd.tendsto_slope.comp hp
  simp only [Function.comp_def,slope_def_field,id_eq,Real.rpow_two,mul_one] at hs
  rw [mul_comm]
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

lemma exp_slope {t : ℕ → ℝ} {z : ℕ → ℂ} {L A : ℂ}
    (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop (𝓝 0))
    (h : Tendsto (fun n => (z n - A) / (t n:ℂ)) atTop (𝓝 L)) :
    Tendsto (fun n => (Complex.exp (z n) - Complex.exp A) / (t n:ℂ)) atTop
      (𝓝 (Complex.exp A * L)) := by
  have hz : Tendsto z atTop (𝓝 A) := by
    have H := (h.mul ht'.ofReal).add_const A
    rw [Complex.ofReal_zero,mul_zero,zero_add] at H
    exact H.congr' (Eventually.of_forall fun n => by
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ht n).ne'),sub_add_cancel])
  have hd := (continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp A).differentiableAt).tendsto
  rw [dslope_same,(Complex.hasDerivAt_exp A).deriv] at hd
  refine ((hd.comp hz).mul h).congr' (Eventually.of_forall fun n => ?_)
  have he := sub_smul_dslope Complex.exp A (z n)
  rw [smul_eq_mul] at he
  simp only [Function.comp_apply,← he]
  ring

variable (hB : ∀ q, |B.val q| ≤ M)
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
include hB ha hb h

theorem exponent_first (hu : 0 < u) :
    Tendsto (fun n => (exponent B (α n) u - ↑(gaussianExponent B u)) / ↑(2-α n))
      atTop (𝓝 ((↑(u^2):ℂ) * shift B u)) := by
  have hp : Tendsto (fun n => u^(α n)) atTop (𝓝 (u^2)) := by
    simpa only [Real.rpow_two] using
      (tendsto_const_nhds (x:=u)).rpow h (Or.inl hu.ne')
  have hr := (hp.ofReal.mul (tendsto_integrated B hB hb h)).add
    ((power_slope hb h hu).ofReal.mul_const (↑((B.variance:ℝ)/2):ℂ))
  have hl : (↑(u^2):ℂ) * integrated B 2 +
      (↑(u^2 * Real.log u):ℂ) * ↑((B.variance:ℝ)/2) = (↑(u^2):ℂ) * shift B u := by
    unfold shift
    push_cast
    ring
  rw [hl] at hr
  refine hr.congr' ?_
  filter_upwards [h.eventually_const_lt (by norm_num : (3/2:ℝ) < 2)] with n hn
  rw [exponent_scale B (ha n) (hb n) hu,exponent_correction B hB hn.le (hb n),
    gaussianExponent]
  have ht : (2:ℂ)-α n ≠ 0 := by exact_mod_cast (sub_pos.mpr (hb n)).ne'
  push_cast
  field_simp
  ring

theorem signedCF_first (hu : 0 < u) :
    Tendsto (fun n =>
      (signedCF B (α n) u - ↑(Real.exp (gaussianExponent B u))) / ↑(2-α n)) atTop
      (𝓝 ((↑(u^2*Real.exp (gaussianExponent B u)):ℂ) * shift B u)) := by
  have ht : Tendsto (fun n => 2-α n) atTop (𝓝 0) := by simpa using h.const_sub (2:ℝ)
  have he := exp_slope (fun n => sub_pos.mpr (hb n)) ht (exponent_first B hB ha hb h hu)
  rw [← Complex.ofReal_exp,mul_left_comm,← mul_assoc,← Complex.ofReal_mul] at he
  exact he

theorem signedCF_real_first (hu : 0 < u) :
    Tendsto (fun n =>
      ((signedCF B (α n) u).re - Real.exp (gaussianExponent B u)) /
        (u^2*Real.exp (gaussianExponent B u)*(2-α n))) atTop
      (𝓝 (coefficient B + (B.variance:ℝ)/2*Real.log u)) := by
  have he := signedCF_first B hB ha hb h hu
  let c := u^2*Real.exp (gaussianExponent B u)
  have hc : 0 < c := by unfold c; positivity
  have hr := (Complex.continuous_re.tendsto _).comp he
  simp only [Function.comp_def,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re,
    Complex.re_ofReal_mul,shift,Complex.add_re,integrated_re B hB] at hr
  have hd := hr.div_const c
  rw [mul_div_cancel_left₀ _ hc.ne'] at hd
  exact hd.congr' (Eventually.of_forall fun n => by rw [div_div,mul_comm (2-α n)])

theorem signedCF_bigO (hu : 0 < u) :
    (fun n => signedCF B (α n) u - ↑(Real.exp (gaussianExponent B u))) =O[atTop]
      (fun n => 2-α n) := by
  obtain ⟨c,hc⟩ := isBigO_iff.mp ((signedCF_first B hB ha hb h hu).isBigO_one ℝ)
  refine isBigO_iff.mpr ⟨c,?_⟩
  filter_upwards [hc] with n hn
  rw [norm_div,Complex.norm_real,norm_one,mul_one] at hn
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_pos.mpr (hb n)).ne')).mp hn

end NonlinearEW.Sharp.Correction.Linear
