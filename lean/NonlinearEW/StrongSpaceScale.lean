import NonlinearEW.Scales

/-!
# Uniform normalization when the limiting strength is positive
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace



variable {α k : ℕ → ℝ} {g₀ c : ℝ}

lemma scale_ratio {α k : ℝ} (ha : 1 < α) (hb : α < 2) (hk : 0 < k) :
    g α k * (2-α) / scale α k^2 = g α k ^ (-(2-α)/α) * correction α := by
  have h₀ := zero_lt_one.trans ha
  have ht := sub_pos.mpr hb
  have hg : 0 < g α k := div_pos hk (sq_pos_of_pos ht)
  have he : g α k * (2-α) = k/(2-α) := by rw [g]; field_simp
  have hh : -(2-α)/α = 1 - α⁻¹*2 := by field_simp; ring
  rw [correction,←Real.mul_rpow hg.le ht.le,he,hh,Real.rpow_sub (by positivity),
    Real.rpow_one,Real.rpow_mul (by positivity),Real.rpow_two,scale]

lemma tau_limit (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => 2-α n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_sub (2:ℝ),
    Eventually.of_forall fun n => sub_pos.mpr (hb n)⟩

lemma scale_ratio_limit (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2)) (hg₀ : 0 < g₀)
    (hg : Tendsto (fun n => g (α n) (k n)) atTop (𝓝 g₀)) :
    Tendsto (fun n => g (α n) (k n) * (2-α n) / scale (α n) (k n)^2) atTop (𝓝 1) := by
  have he := ((h.const_sub 2).neg.div h (by norm_num))
  rw [sub_self,neg_zero,zero_div] at he
  have ht := (hg.rpow he (Or.inl hg₀.ne')).mul (correction_limit hb h)
  rw [Real.rpow_zero,one_mul] at ht
  exact ht.congr fun n => (scale_ratio (ha n) (hb n) (hk n)).symm

lemma exp_over_scale (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2)) (hg₀ : 0 < g₀)
    (hg : Tendsto (fun n => g (α n) (k n)) atTop (𝓝 g₀)) (hc : 0 < c) :
    Tendsto (fun n => Real.exp (-c/(2-α n)) / scale (α n) (k n)) atTop (𝓝 0) := by
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_inv_nhdsGT_zero.comp (tau_limit hb h)).const_mul_atTop hc)
  have hu := (he.div_const c).div hg hg₀.ne'
  rw [zero_div,zero_div] at hu
  have ht := hg.mul (h.const_sub 2)
  rw [sub_self,mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with n
    have h₀ := hk n
    have h₁ := sub_pos.mpr (hb n)
    unfold scale
    positivity
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h₁ := sub_pos.mpr (hb n)
  have h₀ : 0 < g (α n) (k n) := div_pos (hk n) (sq_pos_of_pos h₁)
  have hp := zero_lt_one.trans (ha n)
  have hw : g (α n) (k n) * (2-α n) = k n/(2-α n) := by rw [g]; field_simp
  have hs : g (α n) (k n) * (2-α n) ≤ scale (α n) (k n) := by
    rw [scale,←hw]
    exact Real.self_le_rpow_of_le_one (by positivity) hn.le
      (inv_le_one_of_one_le₀ (ha n).le)
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hs).trans_eq ?_
  simp only [Pi.div_apply,Function.comp_apply,pow_one,div_eq_mul_inv]
  field_simp


end NonlinearEW.StrongSpace
