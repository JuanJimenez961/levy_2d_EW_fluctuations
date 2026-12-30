import NonlinearEW.CorrectionTailCharacteristic

/-!
# Removal of the normalized mark cutoff in the real characteristic-function expansion
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {M : ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2)) (hM : 1 ≤ M)

lemma factor_limit {C : ℝ} (h : Tendsto α atTop (𝓝 2)) (hM : 1 ≤ M) :
    Tendsto (fun n => C / (α n - 1) * M^(1 - α n)) atTop (𝓝 (C / M)) := by
  have hm := zero_lt_one.trans_le hM
  have hp := (tendsto_const_nhds (x:=M)).rpow (h.const_sub 1) (Or.inl hm.ne')
  have ht := ((tendsto_const_nhds (x:=C)).div (h.sub_const 1) (by norm_num)).mul hp
  rw [show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one,
    show (2:ℝ)-1 = 1 by norm_num,div_one,←div_eq_mul_inv] at ht
  exact ht

lemma size_limit (h : Tendsto α atTop (𝓝 2)) (hM : 1 ≤ M) :
    Tendsto (fun n => size (α n) M) atTop (𝓝 0) := by
  have ht := (h.const_sub 2).mul (factor_limit (C:=1) h hM)
  rw [sub_self,zero_mul] at ht
  exact ht.congr fun n => by unfold size; ring

lemma gaussian_value (u : ℝ) :
    charFun (gaussianReal 0 D.data.o.asTest.variance) u =
      (↑(Real.exp (-(u^2)*(variance D:ℝ)/2)) : ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  unfold variance
  ring

include hN ha hb h hM in
theorem linear_limit (u : ℝ) :
    Tendsto (fun n => linearCF D (P n) (N n) (α n) M u) atTop
      (𝓝 (↑(Real.exp (-(u^2)*(variance D:ℝ)/2)) : ℂ)) := by
  have ht := tendsto_signedCF D.data.o.asTest ha hb h u
  rw [gaussian_value D] at ht
  have hh := ((size_limit h hM).const_mul (linearCost D)).const_mul |u|
  rw [mul_zero,mul_zero] at hh
  have hd : Tendsto (fun n => signedCF D.data.o.asTest (α n) u -
      linearCF D (P n) (N n) (α n) M u) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => linear_cf_tail D (hN n) (ha n) (hb n) hM u) hh)
  simpa only [sub_zero,sub_sub_cancel] using ht.sub hd

include hN ha hb h hM in
theorem linear_re (u : ℝ) :
    Tendsto (fun n => (linearCF D (P n) (N n) (α n) M u).re) atTop
      (𝓝 (Real.exp (-(u^2)*(variance D:ℝ)/2))) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using! (Complex.continuous_re.tendsto _).comp (linear_limit D hN ha hb h hM u)

include hN ha hb h hM in
theorem linear_im (u : ℝ) :
    Tendsto (fun n => (linearCF D (P n) (N n) (α n) M u).im) atTop (𝓝 0) := by
  exact (Complex.continuous_im.tendsto _).comp (linear_limit D hN ha hb h hM u)

lemma ratio_le {α C B x y M : ℝ} (ha : 1 < α) (hb : α < 2) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hB : 2-α ≤ B) (he : |x-y| ≤ C * size α M) :
    |x / B| ≤ |y / B| + C / (α-1) * M^(1-α) := by
  have hpos := (sub_pos.mpr hb).trans_le hB
  have hm : 0 ≤ C / (α-1) * M^(1-α) :=
    mul_nonneg (div_nonneg hC (sub_nonneg.mpr ha.le))
      (Real.rpow_nonneg (zero_le_one.trans hM) _)
  have hz := he.trans (le_trans (le_of_eq (show C * size α M =
      C / (α-1) * M^(1-α) * (2-α) by unfold size; ring))
        (mul_le_mul_of_nonneg_left hB hm))
  rw [abs_div,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub x y).trans hz)

/-- A uniform tail of order (2−α) M^(1−α)/(α−1) can be removed
after proving the remainder estimate at every fixed M. The denominator
may be any sequence bounded below by 2−α. -/
theorem remove_cap {X B : ℕ → ℝ} {Y : ℝ → ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2))
    (hC : 0 ≤ C) (hB : ∀ n, 2-α n ≤ B n)
    (he : ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop, |X n - Y M n| ≤ C * size (α n) M)
    (hy : ∀ M : ℝ, 1 ≤ M → Tendsto (fun n => Y M n / B n) atTop (𝓝 0)) :
    Tendsto (fun n => X n / B n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun M : ℝ => C/M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨M,hM,hε'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hε)).exists
  have hh := (hy M hM).abs.add (factor_limit (C:=C) h hM)
  rw [abs_zero,zero_add] at hh
  filter_upwards [he M hM,hh.eventually_lt_const hε'] with n hn hn'
  rw [Real.dist_eq,sub_zero]
  exact (ratio_le (ha n) (hb n) hM hC (hB n) hn).trans_lt hn'

include hN ha hb hβ h in
theorem transfer_general (u : ℝ) (E : ℕ → ℝ) {B : ℕ → ℝ}
    (hB : ∀ n, 2-α n ≤ B n)
    (hE : ∀ M : ℝ, 1 ≤ M → Tendsto (fun n =>
      ((cappedCF D (P n) (N n) (α n) (β n) M u).re -
        (linearCF D (P n) (N n) (α n) M u).re + E n) / B n) atTop (𝓝 0)) :
    Tendsto (fun n => ((fullCF D (P n) (N n) (α n) (β n) u).re -
      (signedCF D.data.o.asTest (α n) u).re + E n) / B n) atTop (𝓝 0) := by
  refine remove_cap (X:=fun n => (fullCF D (P n) (N n) (α n) (β n) u).re -
      (signedCF D.data.o.asTest (α n) u).re + E n)
    (Y:=fun M n => (cappedCF D (P n) (N n) (α n) (β n) M u).re -
      (linearCF D (P n) (N n) (α n) M u).re + E n)
    ha hb h (tailConstant_nn D u) hB ?_ hE
  intro M hM
  filter_upwards with n
  rw [add_sub_add_right_eq_sub]
  exact real_tail D (hN n) (ha n) (hb n) (hβ n) hM u

include hN ha hb hβ h in
/-- The untruncated spatial characteristic function and the signed
linear characteristic function have the same real correction as at
each fixed cutoff, at the scale (2−α)+g. -/
theorem transfer (u : ℝ) (E : ℕ → ℝ)
    (hE : ∀ M : ℝ, 1 ≤ M → Tendsto (fun n =>
      ((cappedCF D (P n) (N n) (α n) (β n) M u).re -
        (linearCF D (P n) (N n) (α n) M u).re + E n) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0)) :
    Tendsto (fun n => ((fullCF D (P n) (N n) (α n) (β n) u).re -
      (signedCF D.data.o.asTest (α n) u).re + E n) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) :=
  transfer_general D hN ha hb hβ h u E
    (fun n => le_add_of_nonneg_right (g_pos (hb n) (strength_pos (ha n) (hβ n))).le) hE

end NonlinearEW.Sharp.Correction
