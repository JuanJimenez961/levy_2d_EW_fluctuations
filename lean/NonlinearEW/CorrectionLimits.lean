import NonlinearEW.CorrectionCap
import NonlinearEW.CorrectionEnergy

/-! The mixed terms at a fixed upper cutoff, relative to the sharp rate. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

lemma wave_re {Y : Ω → ℝ} (u : ℝ) (hY : AEMeasurable Y P) :
    (∫ ω, phase u (Y ω) ∂P).re = ∫ ω, wave u 0 (Y ω) ∂P := by
  rw [int_re (phase_int u hY)]
  simp only [phase,Complex.exp_ofReal_mul_I_re,wave,sub_zero]

lemma third_im {Y : Ω → ℝ} (u : ℝ) (hY : AEMeasurable Y P) :
    (∫ ω, third u 0 (Y ω) ∂P) = u^3 * (∫ ω, phase u (Y ω) ∂P).im := by
  rw [int_im (phase_int u hY)]
  simp only [phase,Complex.exp_ofReal_mul_I_im,third,sub_zero,integral_const_mul]

lemma relative_zero {X k s B : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0))
    (hB : ∀ n, 0 < B n) (hs : ∀ᶠ n in atTop, 0 ≤ s n ∧ s n ≤ B n)
    (hx : ∀ᶠ n in atTop, |X n| ≤ k n * s n) :
    Tendsto (fun n => X n / B n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := hk.abs
  rw [abs_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ ht
  filter_upwards [hs,hx] with n hs' hx'
  dsimp only [comp_apply]
  rw [abs_div,abs_of_pos (hB n),div_le_iff₀ (hB n)]
  exact hx'.trans (mul_le_mul (le_abs_self _) hs'.2 hs'.1 (abs_nonneg _))

lemma small_factor {k s B : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0))
    (hB : ∀ n, 0 < B n) (hs : ∀ n, 0 ≤ s n ∧ s n ≤ B n) :
    Tendsto (fun n => k n * s n / B n) atTop (𝓝 0) := by
  have hh := hk.abs
  rw [abs_zero] at hh
  refine relative_zero hh hB (Eventually.of_forall hs) (Eventually.of_forall fun n => ?_)
  rw [abs_mul, abs_of_nonneg (hs n).1]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include ha hb hβ in
lemma sum_pos (n : ℕ) : 0 < 2-α n + g (α n) (strength (α n) (β n)) :=
  add_pos (sub_pos.mpr (hb n)) (g_pos (hb n) (strength_pos (ha n) (hβ n)))

include ha hb hβ h hg in
lemma scale_le_sum : ∀ᶠ n in atTop, 0 ≤ fluctScale (α n) (β n) ∧
    fluctScale (α n) (β n) ≤ 2-α n + g (α n) (strength (α n) (β n)) := by
  filter_upwards [(scale_limit hb h hg).eventually_lt_const zero_lt_one] with n hn
  exact ⟨(fluctScale_pos (ha n) (hb n) (hβ n)).le, scale_rate (ha n) (hb n) (hβ n) hn.le⟩

include ha hb hβ h hg in
lemma joint_limit (C M : ℝ) :
    Tendsto (fun n => jointCost D M C (α n) (β n)) atTop (𝓝 0) := by
  have hc := cost_limit ha hb hβ h D.ht hg
  have hs := scale_limit hb h hg
  simpa only [jointCost, rms, Vcost, fluctScale, mul_zero, max_self, Real.sqrt_zero, add_zero] using!
    ((((hc.const_mul (kernelCost D M)).max (tendsto_const_nhds (x := (0:ℝ)))).sqrt.const_mul
      (C*D.bound)).add ((hs.const_mul (contraction D M)).const_mul (2*C)))

include ha hb hβ h hg in
lemma first_budget_limit (C M : ℝ) {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 0)) :
    Tendsto (fun n => firstBudget D M C (α n) (β n) (m n) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hk := ((hm.abs.mul_const D.bound).mul_const (b₀ D M)).add
    ((h.const_sub 2).const_mul (C*D.bound^2*b₁ D M))
  rw [abs_zero,zero_mul,zero_mul,sub_self,mul_zero,add_zero] at hk
  have hu := (scale_le_sum ha hb hβ h hg)
  have hu' := sum_pos ha hb hβ
  simp_rw [show ∀ n : ℕ, firstBudget D M C (α n) (β n) (m n) =
      (|m n| * D.bound * b₀ D M + C*D.bound^2*b₁ D M * (2-α n)) * fluctScale (α n) (β n)
      from fun n => by unfold firstBudget; ring]
  have hk' := hk.abs
  rw [abs_zero] at hk'
  refine relative_zero hk' hu' hu ?_
  filter_upwards [hu] with n hn
  exact (abs_mul _ _).trans_le (by rw [abs_of_nonneg hn.1])

include ha hb hβ h hg hM in
lemma second_budget_limit (C : ℝ) :
    Tendsto (fun n => secondBudget D M C (α n) (β n) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hk := ((joint_limit D ha hb hβ h hg C M).mul_const (b₀ D M)).abs
  rw [zero_mul,abs_zero] at hk
  have hu := scale_le_sum ha hb hβ h hg
  have hr : Tendsto (fun n => jointCost D M C (α n) (β n) * (b₀ D M * fluctScale (α n) (β n)) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
    refine relative_zero hk (sum_pos ha hb hβ) hu ?_
    filter_upwards [hu] with n hn
    rw [← mul_assoc,abs_mul,abs_of_nonneg hn.1]
  simpa only [secondBudget, add_div, mul_div_assoc, mul_zero, add_zero] using!
    hr.add ((weightedMass_limit D ha hb hβ h hg hM).const_mul (C * D.bound))
include hN ha hb hβ h hg hM

lemma real_estimates (u : ℝ) : ∀ᶠ n in atTop,
    |mixOne D (P n) (N n) (α n) (β n) M (first u 0)| ≤
      firstBudget D M (freq u) (α n) (β n) (u^3 * (linearCF D (P n) (N n) (α n) M u).im) ∧
    |mixTwo D (P n) (N n) (α n) (β n) M (wave u 0) -
      (linearCF D (P n) (N n) (α n) M u).re * keptMass D (α n) (β n) M| ≤
      secondBudget D M (freq u) (α n) (β n) := by
  have hs := (scale_limit hb h hg).const_mul M
  rw [mul_zero] at hs
  filter_upwards [hs.eventually_lt_const zero_lt_one] with n hn
  have hJ := (linear_spec D (hN n) (ha n) (hb n)
    (ceiling_pos (ha n) (hb n) hM)).mem.aestronglyMeasurable.aemeasurable
  unfold linearCF
  rw [← third_im u hJ,wave_re u hJ]
  exact mixed_cap D (hN n) (ha n) (hb n) (hβ n) hM
    (Sharp.ceiling_le (ha n) (hb n) (hβ n) hn.le)
    (wave_smooth u 0).1 (wave_smooth u 0).2 (fun x => Real.abs_cos_le_one _)

lemma one_limit (u : ℝ) :
    Tendsto (fun n => mixOne D (P n) (N n) (α n) (β n) M (first u 0) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hm := (linear_im D hN ha hb h hM u).const_mul (u^3)
  rw [mul_zero] at hm
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (first_budget_limit D ha hb hβ h hg (freq u) M hm)
  filter_upwards [real_estimates D hN ha hb hβ h hg hM u] with n hn
  rw [comp_apply,abs_div, abs_of_pos (sum_pos ha hb hβ n)]
  exact div_le_div_of_nonneg_right hn.1 (sum_pos ha hb hβ n).le

lemma cross_limit (u : ℝ) :
    Tendsto (fun n => (mixTwo D (P n) (N n) (α n) (β n) M (wave u 0) -
      (linearCF D (P n) (N n) (α n) M u).re * keptMass D (α n) (β n) M) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (second_budget_limit D ha hb hβ h hg hM (freq u))
  filter_upwards [real_estimates D hN ha hb hβ h hg hM u] with n hn
  rw [comp_apply,abs_div, abs_of_pos (sum_pos ha hb hβ n)]
  exact div_le_div_of_nonneg_right hn.2 (sum_pos ha hb hβ n).le
theorem two_limit (u : ℝ) :
    Tendsto (fun n => (mixTwo D (P n) (N n) (α n) (β n) M (wave u 0) -
      Real.exp (-(u^2)*(variance D:ℝ)/2) * ((variance D:ℝ) / (2*Real.pi)) *
      g (α n) (strength (α n) (β n))) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hr := linear_re D hN ha hb h hM u
  have hk := (hr.sub_const (Real.exp (-(u^2)*(variance D:ℝ)/2))).mul_const
    ((variance D:ℝ) / (2*Real.pi))
  rw [sub_self,zero_mul] at hk
  have h₁ := small_factor (s := fun n => g (α n) (strength (α n) (β n))) hk
    (sum_pos ha hb hβ) (fun n => ⟨(g_pos (hb n) (strength_pos (ha n) (hβ n))).le,
      le_add_of_nonneg_left (sub_pos.mpr (hb n)).le⟩)
  have h₂ := hr.mul (keptMass_limit D ha hb hβ h hg hM)
  have ht := ((cross_limit D hN ha hb hβ h hg hM u).add h₂).add h₁
  rw [mul_zero,add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  dsimp only [variance]
  ring
end NonlinearEW.Sharp.Correction
