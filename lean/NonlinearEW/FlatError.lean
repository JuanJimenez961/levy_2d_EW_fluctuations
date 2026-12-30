import NonlinearEW.FlatComparison

/-! The two estimates in Section 3 of the flat manuscript. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T : ℝ}

def Probe.multiplier (D : Probe) (α : ℝ) :=
  8 * (D.t * ((∫ x, ‖D.h x‖) * (1 + D.bound)) * (factor α D.t * 4))

theorem flatCost_exact (D : Probe) (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (h₁ : β ≤ 1) :
    D.flatCost α β (mid α) / fluctScale α β =
      4 * D.t * (∫ x, ‖D.h x‖) * strength α β / ((α-1) * fluctScale α β) +
      (D.multiplier α)^(1/mid α) *
        (g α (strength α β) * fluctScale α β^(α-mid α))^(1/mid α) := by
  have hk := strength_pos hα hβ
  have ha := fluctScale_pos hα h₂ hβ
  have ht := sub_pos.mpr h₂
  have hp₀ := (zero_lt_one.trans hα).trans (mid_left h₂)
  have hs : fluctScale α β ^ α = strength α β / (2-α) := scale_pow hα h₂ hk.le
  have hL : 0 ≤ ∫ x, ‖D.h x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hb := D.bound_nonneg
  have ht₀ := D.ht
  have hf : 0 ≤ D.multiplier α := by
    unfold Probe.multiplier factor
    positivity [heatChaosHp_pos (d:=2) hp₀]
  have he : Profile.testAmount 1 D.bound (∫ x, ‖D.h x‖) α β (mid α) D.t =
      D.multiplier α * (strength α β / (2-α)) * g α (strength α β) := by
    unfold Profile.testAmount Probe.multiplier
    rw [cost_eq hβ h₁, mul_assoc α _ ((cutHeight β)^(mid α-α)), mark_eq hβ h₁,
      show mid α-α = (2-α)/2 by unfold mid; ring,Real.one_rpow]
    unfold strength
    rw [div_div_eq_mul_div]
    ring
  unfold Probe.flatCost Profile.linearCost Profile.highCost
  rw [he,mass_eq hβ h₁,add_div]
  congr 1
  · have h := sub_pos.mpr hα
    field_simp
  · have he' := Real.rpow_pos_of_pos ha (mid α)
    have hg := g_pos h₂ hk
    rw [Real.rpow_sub ha, hs, ← Real.mul_rpow hf (by positivity),
      show D.multiplier α * (g α (strength α β) * (strength α β / (2-α) /
        fluctScale α β ^ mid α)) =
        D.multiplier α * (strength α β / (2-α)) * g α (strength α β) /
          fluctScale α β ^ mid α by ring,
      Real.div_rpow (by positivity) he'.le, ← Real.rpow_mul ha.le,
      mul_one_div_cancel hp₀.ne', Real.rpow_one]

section
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

theorem point_estimate (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
    (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ b : ℝ, 0 < b → b ≤ (β n)⁻¹ →
      ∀ q : SpaceTime 2, 0 ≤ q.1 → q.1 ≤ T →
      let A := g (α n) (strength (α n) (β n))
      (∫⁻ ω, ‖(cutoffSol (α n) (β n) b (β n)⁻¹ (N n ω) q).toReal - 1‖ₑ^mid (α n) ∂P n)
        ≤ 2^mid (α n) * ENNReal.ofReal (factor (α n) T * A) ∧
      (2:ℝ≥0∞)^mid (α n) * ENNReal.ofReal (factor (α n) T * A) ≤ ENNReal.ofReal (C * A) := by
  have hc := cost_limit ha hb hβ h ht hg
  rw [mul_zero] at hc
  let C := 4 * (|factor 2 T| + 1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    beta_small ha (strength_limit hb h hg),
    (factor_limit h ht).eventually (gt_mem_nhds
      (show factor 2 T < |factor 2 T| + 1 by linarith [le_abs_self (factor 2 T)]))]
    with n hc' hs hf
  intro b hpos hmax q hq hq'
  dsimp only
  have hb' := height_eq (hβ n) hs
  have he := cost_eq (hβ n) hs (α n) T
  constructor
  · rw [← hb', ← he]
    exact band_point (hN n) (ha n) (hβ n).le hpos (hb' ▸ hmax)
      (mid_left (hb n)) (mid_right (hb n)) hc'.le q hq hq'
  · have hg' := g_pos (hb n) (strength_pos (ha n) (hβ n))
    have h2 : (2:ℝ≥0∞)^mid (α n) ≤ ENNReal.ofReal 4 := by
      refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (mid_right (hb n)).le).trans ?_
      rw [ENNReal.rpow_two]; norm_num
    refine (mul_le_mul' h2 le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.le (by norm_num)) hg'.le)

theorem error_estimate (D : Probe)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ X : Ω n → ℝ, IsIntegral D.data.o.asTest (α n) (N n) (P n) X →
      let A := fluctScale (α n) (β n)
      let K := strength (α n) (β n)
      (∫ ω, |mildObservation D (N n) (α n) (β n) ω - X ω| ∂P n) ≤
        4 * D.t * (∫ x, ‖D.h x‖) * K / ((α n-1) * A) +
        C * (g (α n) K * A^(α n-mid (α n)))^(1/mid (α n)) := by
  have hc := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at hc
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa only [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hf : Tendsto (fun n => D.multiplier (α n)) atTop (𝓝 (D.multiplier 2)) :=
    ((factor_limit h D.ht).mul_const 4 |>.const_mul
      (D.t * ((∫ x, ‖D.h x‖) * (1 + D.bound)))).const_mul 8
  have ht := hf.rpow ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num))
    (Or.inr (by norm_num))
  let C := |D.multiplier 2 ^ ((1:ℝ)/2)| + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    beta_small ha (strength_limit hb h hg), ht.eventually (gt_mem_nhds
      (show D.multiplier 2 ^ ((1:ℝ)/2) < C by unfold C; linarith [le_abs_self (D.multiplier 2 ^ ((1:ℝ)/2))]))]
    with n hn hs ht'
  intro X hX
  dsimp only
  refine (flat_comparison D (hN n) (ha n) (hβ n)
    (mid_left (hb n)) (mid_right (hb n)) hn.le hX).trans ?_
  rw [flatCost_exact D (ha n) (hb n) (hβ n) hs]
  have hσ := fluctScale_pos (ha n) (hb n) (hβ n)
  have hg' := g_pos (hb n) (strength_pos (ha n) (hβ n))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht'.le (by positivity))

end
end NonlinearEW.Flat
