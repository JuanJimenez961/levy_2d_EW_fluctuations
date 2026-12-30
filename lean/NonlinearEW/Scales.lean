import NonlinearEW.Symbol

/-!
# Couplings and normalization

The only freely chosen coefficient is β. Here k denotes c * β^α.
In the plane τ = 2-α, g = k / τ² and a = (k/τ)^(1/α).
-/
open Filter
open scoped Topology
noncomputable section
namespace NonlinearEW

def coupling (c α k : ℝ) : ℝ := (k / c) ^ α⁻¹

theorem coupling_eq {c α k : ℝ} (hc : 0 < c) (ha : 0 < α) (hk : 0 ≤ k) :
    c * coupling c α k ^ α = k := by
  rw [coupling, Real.rpow_inv_rpow (div_nonneg hk hc.le) ha.ne']
  field_simp

def scale (α k : ℝ) : ℝ := (k / (2 - α)) ^ α⁻¹

theorem scale_pow {α k : ℝ} (ha : 1 < α) (hb : α < 2) (hk : 0 ≤ k) :
    scale α k ^ α = k / (2 - α) :=
  Real.rpow_inv_rpow (div_nonneg hk (sub_nonneg.mpr hb.le)) (by linarith)

/-- Matching the original coefficient in the StablePAM convention c = α. -/
theorem normalized_coupling {α β : ℝ} (ha : 1 < α) (hb : α < 2) (hβ : 0 < β) :
    β / scale α (α * β ^ α) = noiseScale α := by
  have hα : 0 < α := by linarith
  have ht := sub_pos.mpr hb
  have hK := mul_pos hα (Real.rpow_pos_of_pos hβ α)
  have h₀ : 0 < scale α (α * β ^ α) := Real.rpow_pos_of_pos (div_pos hK ht) _
  have he : (β / scale α (α * β ^ α)) ^ α = noiseScale α ^ α := by
    rw [Real.div_rpow hβ.le h₀.le, scale_pow ha hb hK.le, noiseScale_pow ha hb]
    have hpow := Real.rpow_pos_of_pos hβ α
    field_simp
  have h := congrArg (fun x : ℝ => x ^ α⁻¹) he
  simpa only [Real.rpow_rpow_inv (div_pos hβ h₀).le hα.ne',
    Real.rpow_rpow_inv (noiseScale_pos ha hb).le hα.ne'] using h

def g (α k : ℝ) : ℝ := k / (2 - α)^2
def cubicRatio (α k : ℝ) : ℝ := k / (2 - α)^3
def correction (α : ℝ) : ℝ := (2 - α) ^ (-(2 - α)/α)
def exponent (α : ℝ) : ℝ := (α-1)/α

theorem bias_factorization {α k : ℝ} (ha : 1 < α) (hb : α < 2) (hk : 0 < k) :
    g α k / scale α k = correction α * (cubicRatio α k) ^ exponent α := by
  have hα : 0 < α := by linarith
  have ht := sub_pos.mpr hb
  have e : exponent α = 1 - α⁻¹ := by unfold exponent; field_simp
  have e' : -(2-α)/α - 3 * exponent α = α⁻¹ - 2 := by rw [e]; field_simp; ring
  unfold g scale correction cubicRatio
  rw [Real.div_rpow hk.le ht.le, Real.div_rpow hk.le (pow_nonneg ht.le 3),
    ← Real.rpow_natCast_mul ht.le]
  push_cast
  calc
    _ = (k ^ (1-α⁻¹)) * (2 - α) ^ (α⁻¹ - 2) := by
      rw [Real.rpow_sub hk, Real.rpow_one, Real.rpow_sub ht, Real.rpow_two]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ = _ := by
      rw [← e, ← e', Real.rpow_sub ht]
      ring

section Limits
variable {α k : ℕ → ℝ}

theorem correction_limit (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => correction (α n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 2 - α n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using h.const_sub (2:ℝ), Eventually.of_forall (fun n => sub_pos.mpr (hb n))⟩
  have hl : Tendsto (fun n => Real.log (2 - α n) * (2 - α n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp ht
  have hn := (hl.neg.div h (by norm_num)).rexp
  rw [neg_zero, zero_div, Real.exp_zero] at hn
  apply hn.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.div_apply, correction, Real.rpow_def_of_pos (sub_pos.mpr (hb n))]
  congr 1
  ring

theorem exponent_limit (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => exponent (α n)) atTop (𝓝 (1/2)) := by
  simpa only [exponent, Pi.div_apply, show (2:ℝ)-1=1 by norm_num] using!
    (h.sub_const 1).div h (by norm_num)

theorem bias_limit (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2)) {limitRatio : ℝ}
    (hr : Tendsto (fun n => cubicRatio (α n) (k n)) atTop (𝓝 limitRatio)) :
    Tendsto (fun n => g (α n) (k n) / scale (α n) (k n)) atTop (𝓝 (Real.sqrt limitRatio)) := by
  have hf := (correction_limit hb h).mul (hr.rpow (exponent_limit h) (Or.inr (by norm_num)))
  rw [one_mul, ← Real.sqrt_eq_rpow] at hf
  exact hf.congr' (Eventually.of_forall fun n => (bias_factorization (ha n) (hb n) (hk n)).symm)

theorem cubic_limit_of_bias_limit (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
    (hk : ∀ n, 0 < k n) (h : Tendsto α atTop (𝓝 2)) {b : ℝ}
    (hu : Tendsto (fun n => g (α n) (k n) / scale (α n) (k n)) atTop (𝓝 b)) :
    Tendsto (fun n => cubicRatio (α n) (k n)) atTop (𝓝 (b^2)) := by
  have ht := (hu.div (correction_limit hb h) one_ne_zero).rpow
    ((exponent_limit h).inv₀ (by norm_num)) (Or.inr (by norm_num))
  rw [div_one, one_div, inv_inv, Real.rpow_two] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have he : 0 < exponent (α n) := div_pos (sub_pos.mpr (ha n)) (by linarith [ha n])
  have hc : 0 < correction (α n) := Real.rpow_pos_of_pos (sub_pos.mpr (hb n)) _
  have hr : 0 < cubicRatio (α n) (k n) := div_pos (hk n) (pow_pos (sub_pos.mpr (hb n)) _)
  change ((g (α n) (k n) / scale (α n) (k n)) / correction (α n)) ^ (exponent (α n))⁻¹ = _
  rw [bias_factorization (ha n) (hb n) (hk n), mul_div_cancel_left₀ _ hc.ne',
    Real.rpow_rpow_inv hr.le he.ne']

theorem cubic_iff (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => g (α n) (k n) / scale (α n) (k n)) atTop (𝓝 0) ↔
    Tendsto (fun n => cubicRatio (α n) (k n)) atTop (𝓝 0) := by
  constructor
  · intro h₁
    simpa using cubic_limit_of_bias_limit ha hb hk h h₁
  · intro h₁
    simpa using bias_limit ha hb hk h h₁

theorem bias_diverges (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hk : ∀ n, 0 < k n)
    (h : Tendsto α atTop (𝓝 2))
    (hr : Tendsto (fun n => cubicRatio (α n) (k n)) atTop atTop) :
    Tendsto (fun n => g (α n) (k n) / scale (α n) (k n)) atTop atTop := by
  have hv : Tendsto (fun n => (cubicRatio (α n) (k n)) ^ exponent (α n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hr)
    filter_upwards [hr.eventually (eventually_ge_atTop 1),
        (exponent_limit h).eventually (le_mem_nhds (by norm_num : (1:ℝ)/4<1/2))] with n h₁ h₂
    exact Real.rpow_le_rpow_of_exponent_le h₁ h₂
  exact ((correction_limit hb h).pos_mul_atTop zero_lt_one hv).congr'
    (Eventually.of_forall fun n => (bias_factorization (ha n) (hb n) (hk n)).symm)
end Limits
end NonlinearEW
