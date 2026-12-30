import NonlinearEW.CorrectionEnergyShare

/-! Limits for the rescaled time variable and the normalized error integral. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange

variable {A B : ℕ → ℝ}
  (ha : ∀ n, 1 < A n) (hb : ∀ n, A n < 2) (hp : ∀ n, 0 < B n)
  (h : Tendsto A atTop (𝓝 2))
  (hg : Tendsto (fun n => g (A n) (strength (A n) (B n))) atTop (𝓝 0))

lemma small_log {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hf₀ : ∀ n, 0 < f n) :
    Tendsto (fun n => f n * log (f n)) atTop (𝓝 0) := by
  have h₀ : Tendsto f atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf,Eventually.of_forall hf₀⟩
  simpa only [comp_def,Real.rpow_one,mul_comm] using
    (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp h₀

include ha hb hp in
lemma share_small {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => share (A n) (B n) * f n) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun n => |f n|)
  · intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (share_pos (ha n) (hb n) (hp n))]
    exact mul_le_of_le_one_left (abs_nonneg _) (share_le (ha n) (hb n) (hp n))
  · simpa only [abs_zero] using hf.abs

include h in
lemma tau_limit : Tendsto (fun n => 2 - A n) atTop (𝓝 0) := by
  simpa only [sub_self] using h.const_sub 2

include ha hb hp h hg

lemma share_log_limit :
    Tendsto (fun n => share (A n) (B n) * ((2-A n) * log (fluctScale (A n) (B n))))
      atTop (𝓝 0) := by
  have ht := small_log (tau_limit h) fun n => sub_pos.mpr (hb n)
  have hk := small_log hg fun n => g_pos (hb n) (strength_pos (ha n) (hp n))
  have hv := hk.abs.add ht.abs
  rw [abs_zero,add_zero] at hv
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact share_log (ha n) (hb n) (hp n)) hv

lemma share_shift_limit (s M : ℝ) :
    Tendsto (fun n => share (A n) (B n) * shift (A n) (B n) M s) atTop (𝓝 0) := by
  have ht := small_log (tau_limit h) fun n => sub_pos.mpr (hb n)
  have hv := (((share_small ha hb hp (tau_limit h)).mul_const (log s-2*log M)).add
    ((share_small ha hb hp ht).div_const 4)).sub (share_log_limit ha hb hp h hg)
  rw [zero_mul,zero_div,zero_add,sub_zero] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  simp only [shift,gap_fourth (hb n),Real.log_rpow (sub_pos.mpr (hb n))]
  ring

lemma duration_limit (s M : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun n => share (A n) (B n) * (duration (A n) (B n) M s x y - (x+y)))
      atTop (𝓝 0) := by
  have hv := (share_shift_limit ha hb hp h hg s M).abs.add
    ((share_log_limit ha hb hp h hg).abs.mul_const (x+y))
  rw [abs_zero,zero_mul,add_zero] at hv
  refine squeeze_zero_norm' ?_ hv
  filter_upwards [(scale_limit hb h hg).eventually_lt_const zero_lt_one] with n hn
  rw [Real.norm_eq_abs]
  exact duration_error (ha n) (hb n) (hp n) hn.le hx hy s M

include hM in
theorem integral_limit :
    Tendsto (fun n => share (A n) (B n) *
      ((∫ p, row D (A n) (B n) M false p ∂law) - 2 * (D.data.o.asTest.variance:ℝ)))
        atTop (𝓝 0) := by
  let F (n : ℕ) (p : Triple) :=
    share (A n) (B n) * (row D (A n) (B n) M false p - shape D p)
  have hs : ∀ᶠ n in atTop, fluctScale (A n) (B n) ≤ 1 :=
    (scale_limit hb h hg).eventually_le_const zero_lt_one
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) law :=
    Eventually.of_forall fun n => ((row_meas D (A n) (B n) M false).aestronglyMeasurable.sub
      (shape_int D).aestronglyMeasurable).const_mul _
  have hbound : ∀ᶠ n in atTop, ∀ᵐ p ∂law, ‖F n p‖ ≤ majorant D p := by
    filter_upwards [hs] with n hn
    filter_upwards [law_ae] with p hp'
    have hr := row_le D (ha n) (hb n) (hp n) hM hn p hp'.1.le hp'.2.le
    have h₀ := row_nn D (ha n) (hb n) (hp n) hM false p
    have h₁ : 0 ≤ shape D p := mul_nonneg (sq_nonneg _) (add_nonneg hp'.1.le hp'.2.le)
    have h₂' : shape D p ≤ majorant D p := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (budget_nonneg D)) (sq_nonneg _)
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (share_pos (ha n) (hb n) (hp n))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (share_le (ha n) (hb n) (hp n))).trans
      (abs_sub_le_iff.mpr ⟨(sub_le_self _ h₁).trans hr,(sub_le_self _ h₀).trans h₂'⟩)
  have hpoint : ∀ᵐ p ∂law, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    filter_upwards [law_ae] with p hp'
    have hv := (duration_limit ha hb hp h hg p.1.1 M hp'.1.le hp'.2.le).const_mul (D.phi p.1 ^ 2)
    rw [mul_zero] at hv
    refine hv.congr' (Eventually.of_forall fun n => ?_)
    simp only [F,row,multiplier,Bool.false_eq_true,↓reduceIte,one_mul,shape]
    ring
  have hv := tendsto_integral_filter_of_dominated_convergence (f:=fun _ => (0:ℝ))
    (majorant D) hmeas hbound (majorant_int D) hpoint
  rw [integral_zero] at hv
  refine hv.congr' ?_
  filter_upwards [hs] with n hn
  unfold F
  rw [integral_const_mul,integral_sub (row_int D (ha n) (hb n) (hp n) hM hn)
    (shape_int D),shape_integral D]

end EnergyChange
end NonlinearEW.Sharp.Expansion
