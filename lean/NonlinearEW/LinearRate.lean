import NonlinearEW.LinearObservation

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


def testFactor (α : ℝ) :=
  8 * (D.o.time * ((∫ x, ‖D.o.terminal x‖) * (1 + D.o.C * D.o.C)) *
    (factor α D.o.time * (4*D.o.C ^ mid α)))

theorem testAmount_eq (hβ : 0<β) (h₁ : β≤1) (α : ℝ) :
    Profile.testAmount D.o.C (D.o.C*D.o.C) (∫ x, ‖D.o.terminal x‖)
      α β (mid α) D.o.time =
      D.testFactor α * (strength α β / (2-α)) * g α (strength α β) := by
  unfold Profile.testAmount testFactor
  rw [cost_eq hβ h₁, mul_assoc α _ ((cutHeight β)^(mid α-α)), mark_eq hβ h₁,
    show mid α-α = (2-α)/2 by unfold mid; ring]
  unfold strength
  rw [div_div_eq_mul_div]
  ring

theorem markAdjustment {k : ℝ} (hα : 1<α) (h₂ : α<2) (hk : 0<k) :
    k / (2-α) * g α k / (scale α k) ^ mid α =
      (g α k) ^ (1 - (2-α)/(2*α)) * (correction α) ^ (1/2:ℝ) := by
  have h₀ := zero_lt_one.trans hα
  have ht := sub_pos.mpr h₂
  have hg := g_pos h₂ hk
  have hj : k / (2-α) = g α k * (2-α) := by unfold g; field_simp
  have hr : α⁻¹ * mid α = 1 + (2-α)/(2*α) := by unfold mid; field_simp; ring
  unfold scale correction
  rw [hj, ← Real.rpow_mul (mul_pos hg ht).le, hr, Real.rpow_add (mul_pos hg ht),
    Real.rpow_one, Real.mul_rpow hg.le ht.le, Real.rpow_sub hg, Real.rpow_one,
    ← Real.rpow_mul ht.le, show -(2-α)/α*(1/2) = -((2-α)/(2*α)) by ring,
    Real.rpow_neg ht.le]
  field_simp

theorem oneCost_eq (hα : 1<α) (h₂ : α<2) (hβ : 0<β) (h₁ : β≤1) :
    D.oneCost α β (mid α) / fluctScale α β =
     ((∫ x, ‖D.o.terminal x‖) * 4 * D.o.time * D.o.C) *
        (2-α)/(α-1) * (fluctScale α β)^(α-1) +
     (D.testFactor α * ((g α (strength α β)) ^ (1 - (2-α)/(2*α))
        * (correction α) ^ (1/2:ℝ))) ^ (1/mid α) := by
  have hk := strength_pos hα hβ
  have ha := fluctScale_pos hα h₂ hβ
  have ht := sub_pos.mpr h₂
  have hp0 := (zero_lt_one.trans hα).trans (mid_left h₂)
  have hs : fluctScale α β ^ α = strength α β / (2-α) := scale_pow hα h₂ hk.le
  have hn := D.o.nn
  have hc := D.o.pos
  have hl : 0 ≤ ∫ x, ‖D.o.terminal x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hf : 0 ≤ D.testFactor α := by
    unfold testFactor factor
    positivity [heatChaosHp_pos (d:=2) hp0]
  unfold oneCost Profile.linearCost Profile.highCost
  rw [D.testAmount_eq hβ h₁,mass_eq hβ h₁,add_div]
  congr 1
  · rw [Real.rpow_sub ha,Real.rpow_one,hs]
    field_simp
  · rw [← markAdjustment hα h₂ hk, ← mul_div_assoc _ _ ((scale α (strength α β)) ^ mid α),
        Real.div_rpow (by positivity [g_pos h₂ hk]) (Real.rpow_nonneg
          (scale_pos h₂ hk).le _),one_div,Real.rpow_rpow_inv (scale_pos h₂ hk).le hp0.ne',
        ← mul_assoc (D.testFactor α) (strength α β / (2-α))]
    rfl


section Limit
variable {α β : ℕ → ℝ}

theorem testFactor_limit (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => D.testFactor (α n)) atTop (𝓝 (D.testFactor 2)) := by
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (mid 2)) :=
    (h.add_const 2).div_const 2
  have hM := (tendsto_const_nhds (x:=D.o.C)).rpow hm (Or.inr (by norm_num [mid]))
  exact (((factor_limit h D.o.pos).mul (hM.const_mul 4)).const_mul _).const_mul _

theorem oneCost_limit (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2)
    (hβ : ∀ n, 0<β n) (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    Tendsto (fun n => 2 * D.oneCost (α n) (β n) (mid (α n)) / fluctScale (α n) (β n))
      atTop (𝓝 0) := by
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa only [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hτ := h.const_sub 2
  have hfa := D.testFactor_limit h
  have hpow := (scale_limit h₂ h hg).rpow (h.sub_const 1) (Or.inr (by norm_num))
  have hlin := ((hτ.const_mul ((∫ x, ‖D.o.terminal x‖) * 4 * D.o.time * D.o.C)).div
    (h.sub_const 1) (by norm_num)).mul hpow
  have hE := (hτ.div (h.const_mul 2) (by norm_num)).const_sub 1
  have hh := hg.rpow hE (Or.inr (by norm_num))
  have hadj := (correction_limit h₂ h).rpow (tendsto_const_nhds (x:=(1:ℝ)/2))
    (Or.inl (by norm_num))
  have htop := (hfa.mul (hh.mul hadj)).rpow ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num))
    (Or.inr (by norm_num))
  have ht := (hlin.add htop).const_mul 2
  rw [sub_self, mul_zero, zero_div, zero_mul, zero_div, sub_zero, Real.rpow_one,
    zero_mul, mul_zero, Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0), add_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards [beta_small ha (strength_limit h₂ h hg)] with n hn
  rw [mul_div_assoc, D.oneCost_eq (ha n) (h₂ n) (hβ n) hn]
  rfl

end Limit

end Data
end White
end NonlinearEW
