import NonlinearEW.Scales

/-! Rate estimates used by the fluctuation theorems. -/
open Filter
open scoped Topology
noncomputable section
namespace NonlinearEW

def weakError (α k : ℝ) : ℝ :=
  (g α k)^((2-(2-α)/2)⁻¹) + scale α k +
    (scale α k)^(α-1) * (1 + |Real.log (scale α k)| + (2-α))

theorem g_pos {α k : ℝ} (hb : α < 2) (hk : 0 < k) : 0 < g α k :=
  div_pos hk (pow_pos (sub_pos.mpr hb) _)

theorem scale_pos {α k : ℝ} (hb : α < 2) (hk : 0 < k) : 0 < scale α k :=
  Real.rpow_pos_of_pos (div_pos hk (sub_pos.mpr hb)) _

variable {α k : ℕ → ℝ}

theorem scale_limit (hb : ∀ n, α n < 2)
    (h : Tendsto α atTop (𝓝 2)) (hg : Tendsto (fun n => g (α n) (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => scale (α n) (k n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => k n / (2-α n)) atTop (𝓝 0) := by
    have hv := hg.mul (h.const_sub 2)
    rw [zero_mul] at hv
    apply hv.congr'
    refine Eventually.of_forall (fun n => ?_)
    change g (α n) (k n) * (2-α n) = _
    unfold g
    have hn := (sub_pos.mpr (hb n)).ne'
    field_simp
  have hr := he.rpow (h.inv₀ (by norm_num)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0)] at hr
  exact hr

theorem weakError_limit (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2)) (hg : Tendsto (fun n => g (α n) (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => weakError (α n) (k n)) atTop (𝓝 0) := by
  let a := fun n => scale (α n) (k n)
  have h₀ : Tendsto a atTop (𝓝 0) := scale_limit hb h hg
  have hp (n : ℕ) := scale_pos (hb n) (hk n)
  have h₁ : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀, Eventually.of_forall hp⟩
  have h₂ := ((tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2)).comp h₁).abs
  rw [abs_zero] at h₂
  have h₃ := h₀.rpow (tendsto_const_nhds (x := (1:ℝ)/2)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] at h₃
  have h₄ : Tendsto (fun n => (a n)^(α n-1) * (1 + |Real.log (a n)| + (2-α n)))
      atTop (𝓝 0) := by
    have h₅ := (h₃.const_mul 2).add h₂
    rw [mul_zero, zero_add] at h₅
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₅
    · refine Eventually.of_forall fun n => ?_
      have ha : 0 < a n := hp n
      have ht := sub_pos.mpr (hb n)
      positivity
    · filter_upwards [h₀.eventually (gt_mem_nhds zero_lt_one),
        h.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/2 < 2))] with n han hα
      have ha : 0 < a n := hp n
      have hl := Real.rpow_le_rpow_of_exponent_ge ha han.le
        (by linarith : (1:ℝ)/2 ≤ α n-1)
      have ht := sub_pos.mpr (hb n)
      change a n ^ (α n - 1) * (1 + |Real.log (a n)| + (2 - α n)) ≤
        2 * (a n) ^ ((1:ℝ)/2) + |Real.log (a n) * (a n) ^ ((1:ℝ)/2)|
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
      exact (mul_le_mul hl (show 1 + |Real.log (a n)| + (2 - α n) ≤ 2 + |Real.log (a n)| by
        linarith) (by positivity) (by positivity)).trans_eq (by ring)
  have h₆ : Tendsto (fun n => (2-(2-α n)/2)⁻¹) atTop (𝓝 ((2:ℝ)⁻¹)) := by
    simpa using (((h.const_sub 2).div_const 2).const_sub 2).inv₀ (by norm_num)
  have h₇ := hg.rpow h₆ (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0)] at h₇
  simpa only [add_zero, weakError, a] using (h₇.add h₀).add h₄

/-- The stable weak-coupling estimate is of smaller order than the curvature
term, at the critical index and above. Here S is ℓ or ε^(2-d(α-1)). -/
theorem stable_error_le {β α c S l p : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hl : 0 < l) (hs : l ≤ S)
    (hp : 0 < p) (hp2 : p ≤ 2) (hQ : c * β^α * S * l ≤ 1) :
    (c * β^α * S * l) ^ p⁻¹ ≤
      Real.sqrt c * β^((2-α)/2) * (β^(α-1) * S) := by
  have hS : 0 < S := hl.trans_le hs
  have hQ0 : 0 < c * β^α * S * l := by positivity
  have h := Real.rpow_le_rpow_of_exponent_ge hQ0 hQ
    (one_div_le_one_div_of_le hp hp2)
  rw [one_div p, ← Real.sqrt_eq_rpow] at h
  apply h.trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le,
    ← Real.rpow_mul_natCast hβ.le, ← Real.rpow_mul_natCast hβ.le]
  push_cast
  have he := Real.rpow_add hβ ((2-α)/2*2) ((α-1)*2)
  rw [show (2-α)/2*2 + (α-1)*2=α by ring] at he
  calc
    _ ≤ c * β^α * S * S := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [he]; ring

end NonlinearEW
