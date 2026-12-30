import NonlinearEW.PositiveChainMass

/-!
# A common subcritical range for the energy estimates

The buffer lies halfway between the largest possible series parameter
and the convergence radius. This leaves room to absorb a polynomial
factor in the order of the integral.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace NonlinearEW.Positive

def slopeCap (b : ℝ) := exp b / (4*π)
def window (G b : ℝ) := G * exp b / (4*π)
def buffer (G b : ℝ) := (window G b + radius) / 2

theorem slopeCap_pos (b : ℝ) : 0 < slopeCap b := by unfold slopeCap; positivity

theorem window_pos {G : ℝ} (hG : 0 < G) (b : ℝ) : 0 < window G b := by
  unfold window
  positivity

theorem buffer_inside {G b : ℝ} (hG : 0 < G) (h : G * exp b < critical) :
    buffer G b ∈ Ioo 0 radius := by
  have hw : window G b ∈ Ioo 0 radius := subcritical ⟨mul_pos hG (exp_pos _),h⟩
  unfold buffer
  constructor <;> linarith [hw.1,hw.2]

theorem window_lt {G b : ℝ} (hG : 0 < G) (h : G * exp b < critical) :
    window G b < buffer G b := by
  have hw : window G b ∈ Ioo 0 radius := subcritical ⟨mul_pos hG (exp_pos _),h⟩
  unfold buffer
  linarith [hw.2]

structure Region (κ M τ T G b : ℝ) : Prop where
  lambda : 0 < κ
  bound : κ ≤ G
  cap : 1 ≤ M
  exponential : M ≤ exp (b/τ)
  pos : 0 < τ
  small : τ ≤ 1/2
  horizon : 0 < T
  margin : G * exp b < critical
  denom : T*τ*C (buffer G b) ≤ 1/2

theorem region_eventually {T G b : ℝ} (hT : 0 < T) (h : G * exp b < critical) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ κ M : ℝ, 0 < κ → κ ≤ G → 1 ≤ M → M ≤ exp (b/τ) →
      Region κ M τ T G b := by
  have he : Tendsto (fun τ : ℝ => T*τ*C (buffer G b)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.const_mul T).mul_const (C (buffer G b))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with τ hτ hr
  intro κ M hk hk' hm hm'
  exact ⟨hk,hk',hm,hm',hτ.1,hτ.2.le,hT,h,le_of_lt hr⟩

theorem fixed_cap_eventually {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), M ≤ exp (b/τ) := by
  have he : Tendsto (fun τ : ℝ => log M * τ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul (log M)
  filter_upwards [self_mem_nhdsWithin,he.eventually (gt_mem_nhds hb)] with τ hτ hr
  rcases lt_or_ge 0 M with hm|hm
  · exact (Real.log_le_iff_le_exp hm).mp ((le_div_iff₀ hτ).mpr (le_of_lt hr))
  exact hm.trans (exp_pos _).le

namespace Region
variable {κ M τ T G b : ℝ} (h : Region κ M τ T G b)
include h

theorem upper_pos : 0 < G := h.lambda.trans_le h.bound
theorem cap_pos : 0 < M := zero_lt_one.trans_le h.cap
theorem inner : buffer G b ∈ Ioo 0 radius := buffer_inside h.upper_pos h.margin
theorem mass_upper : M ^ τ ≤ exp b := by
  rw [Real.rpow_def_of_pos h.cap_pos,exp_le_exp,← le_div_iff₀ h.pos]
  exact (Real.log_le_iff_le_exp h.cap_pos).mpr h.exponential

theorem linear : zParam κ M τ ≤ slopeCap b * κ := by
  rw [zParam,slopeCap,div_mul_eq_mul_div,mul_comm (exp b)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.mass_upper h.lambda.le)
    (by positivity)

theorem window_le : zParam κ M τ ≤ window G b := by
  rw [window,mul_div_assoc,mul_comm G]
  exact h.linear.trans (mul_le_mul_of_nonneg_left h.bound (slopeCap_pos b).le)

theorem below : zParam κ M τ < buffer G b :=
  h.window_le.trans_lt (window_lt h.upper_pos h.margin)

theorem zpos : 0 < zParam κ M τ :=
  div_pos (mul_pos h.lambda (Real.rpow_pos_of_pos h.cap_pos _)) (by positivity)

theorem inside : zParam κ M τ ∈ Ioo 0 radius := ⟨h.zpos,h.below.trans h.inner.2⟩

theorem base_le : κ / (4*π) ≤ zParam κ M τ :=
  div_le_div_of_nonneg_right (le_mul_of_one_le_right h.lambda.le
    (Real.one_le_rpow h.cap h.pos.le)) (by positivity)

theorem base_inside : κ / (4*π) ∈ Ioo 0 radius :=
  ⟨div_pos h.lambda (by positivity), h.base_le.trans_lt h.inside.2⟩

theorem C_le : C (zParam κ M τ) ≤ C (buffer G b) :=
  (strictMonoOn_C h.inside h.inner h.below).le

theorem U_le : U (zParam κ M τ) ≤ U (buffer G b) :=
  (strictMonoOn_U h.inside h.inner h.below).le

theorem half : T*τ*C (zParam κ M τ) ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left h.C_le (mul_nonneg h.horizon.le h.pos.le)).trans h.denom

theorem denominator : T*τ*C (zParam κ M τ) < 1 :=
  h.half.trans_lt (by norm_num)

theorem z_shift :
    zParam κ M τ - κ / (4*π) ≤ slopeCap b * log M * κ * τ := by
  have hm := Real.rpow_pos_of_pos h.cap_pos τ
  have hr := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hm) hm.le
  rw [sub_mul,one_mul,inv_mul_cancel₀ hm.ne',Real.log_rpow h.cap_pos] at hr
  have h' := hr.trans (mul_le_mul_of_nonneg_left h.mass_upper
    (mul_nonneg h.pos.le (log_nonneg h.cap)))
  calc
    _ = κ * (M^τ - 1) / (4*π) := by unfold zParam; ring
    _ ≤ κ * (τ * log M * exp b) / (4*π) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' h.lambda.le) (by positivity)
    _ = _ := by unfold slopeCap; ring

end Region
end NonlinearEW.Positive
