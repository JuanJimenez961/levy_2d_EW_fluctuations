import NonlinearEW.ExpansionScale

/-! Second-order expansion for smooth bounded observables. The remainder is o(g) at fixed cap. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {C M : ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include h hg in
lemma step_limit : Tendsto (fun n => step (α n) (β n)) atTop (𝓝 0) := by
  simpa only [sub_self,Real.sqrt_zero,add_zero] using! hg.sqrt.add (h.const_sub 2).sqrt.sqrt

include hN ha hb hβ h hg hM

theorem smooth_order {f d e k : ℝ → ℝ} (hf : Smooth f d e C) (h₀ : ∀ x, |f x| ≤ C)
    (hd : Smooth d e k C) :
    ∀ᶠ n in atTop, |rowError D (P n) (N n) (α n) (β n) M f d e| ≤
      prefactor D M C * step (α n) (β n) * g (α n) (strength (α n) (β n)) := by
  have hc := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at hc
  have hf' := factor_limit h D.ht
  rw [factor_two] at hf'
  have hs : Tendsto (fun n => M * fluctScale (α n) (β n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (scale_limit hb h hg).const_mul M
  filter_upwards [hc.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hf'.eventually_lt_const (lt_add_one (4/Real.pi)),hs.eventually_lt_const zero_lt_one,
    (step_limit h hg).eventually_lt_const zero_lt_one,
    beta_small ha (strength_limit hb h hg)] with n hc hf' hs ht hy
  refine row_bound D (hN n) (ha n) (hb n) (hβ n) hM hc.le ?_ hs.le ht.le hf h₀ hd
  rw [cost_eq (hβ n) hy]
  exact mul_le_mul_of_nonneg_right hf'.le (g_pos (hb n) (strength_pos (ha n) (hβ n))).le

theorem smooth_limit {f d e k : ℝ → ℝ} (hf : Smooth f d e C) (h₀ : ∀ x, |f x| ≤ C)
    (hd : Smooth d e k C) {B : ℕ → ℝ}
    (hB : ∀ n, g (α n) (strength (α n) (β n)) ≤ B n) :
    Tendsto (fun n => rowError D (P n) (N n) (α n) (β n) M f d e / B n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hl := (step_limit h hg).const_mul (prefactor D M C)
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hl
  filter_upwards [smooth_order D hN ha hb hβ h hg hM hf h₀ hd] with n hn
  have hp := (g_pos (hb n) (strength_pos (ha n) (hβ n))).trans_le (hB n)
  rw [comp_apply,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hn.trans (mul_le_mul_of_nonneg_left (hB n)
    (mul_nonneg (abs_nonneg _) (step_pos (hb n) _).le))

end NonlinearEW.Sharp.Expansion
