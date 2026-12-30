import NonlinearEW.PositiveLimit

/-!
# The linear coupling scale and its converse

Write `τ = 2 - α`. The exact change of variables between `β / τ` and
the effective coupling contains `exp (-τ log τ)`. This tends to one,
including for sequences whose effective coupling tends to zero.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Real Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open NonlinearEW.White (strength fluctScale)


def effective (α β : ℝ) := g α (strength α β)

theorem effective_eq (α β : ℝ) :
    effective α β = α * β ^ α / (2-α)^2 := rfl

theorem effective_scale {α β : ℝ} (ha : 1 < α) (ht : α < 2) (hb : 0 < β) :
    effective α β = fluctScale α β ^ α / (2-α) := by
  change strength α β / (2-α)^2 = scale α (strength α β) ^ α / (2-α)
  rw [scale_pow ha ht (White.strength_pos ha hb).le,sq,div_div]

theorem effective_ratio {α β : ℝ} (ht : α < 2) (hb : 0 ≤ β) :
    effective α β = α * (β/(2-α))^α * exp (smallScale (2-α)) := by
  have hτ := sub_pos.mpr ht
  have he : exp (smallScale (2-α)) = (2-α)^(α-2) := by
    rw [smallScale,ell,Real.rpow_def_of_pos hτ]
    congr 1
    ring
  rw [he,Real.div_rpow hb hτ.le,Real.rpow_sub hτ,Real.rpow_two,effective_eq]
  have hp := Real.rpow_pos_of_pos hτ α
  field_simp

theorem ratio_effective {α β : ℝ} (ha : 0 < α) (ht : α < 2) (hb : 0 ≤ β) :
    β/(2-α) = (effective α β / (α * exp (smallScale (2-α)))) ^ α⁻¹ := by
  have hτ := sub_pos.mpr ht
  rw [effective_ratio ht hb,mul_right_comm,
    mul_div_cancel_left₀ _ (mul_pos ha (exp_pos _)).ne',
    Real.rpow_rpow_inv (by positivity) ha.ne']

theorem normalized_effective {α β : ℝ} (ha : 1 < α) (ht : α < 2) (hb : 0 < β) :
    fluctScale α β / √(2*(2-α)) =
      (effective α β / 2 * exp (-(smallScale (2*(2-α))) / 4)) ^ α⁻¹ := by
  have hp := zero_lt_one.trans ha
  have hτ := sub_pos.mpr ht
  have hz : 0 < 2*(2-α) := by positivity
  have hb' : 0 < fluctScale α β :=
    Real.rpow_pos_of_pos (div_pos (White.strength_pos ha hb) hτ) _
  have he : exp (-(smallScale (2*(2-α))) / 4) = (2*(2-α))^(1-α/2) := by
    rw [smallScale,ell,Real.rpow_def_of_pos hz]
    congr 1
    ring
  have hh : (fluctScale α β / √(2*(2-α))) ^ α =
      effective α β / 2 * exp (-(smallScale (2*(2-α))) / 4) := by
    rw [Real.div_rpow hb'.le (sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hz.le,
      one_div,inv_mul_eq_div,he,Real.rpow_sub hz,Real.rpow_one,effective_scale ha ht hb]
    field_simp
  rw [← hh,Real.rpow_rpow_inv (by positivity) hp.ne']

section Limits
variable {ι : Type*} {l : Filter ι} {α β : ι → ℝ} {b k : ℝ}

theorem tau_tendsto (ht : Tendsto α l (𝓝[<] 2)) :
    Tendsto (fun i => 2-α i) l (𝓝[>] 0) := by
  obtain ⟨ha,hb⟩ := tendsto_nhdsWithin_iff.mp ht
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ha.const_sub (2:ℝ),
    hb.mono fun i h => show 0 < 2-α i from sub_pos.mpr h⟩

theorem effective_tendsto (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 ≤ β i)
    (h : Tendsto (fun i => β i/(2-α i)) l (𝓝 b)) :
    Tendsto (fun i => effective (α i) (β i)) l (𝓝 (2*b^2)) := by
  obtain ⟨ha,ha'⟩ := tendsto_nhdsWithin_iff.mp ht
  have hx := (ha.mul (h.rpow ha (Or.inr (by norm_num)))).mul
    (smallScale_tendsto.comp (tau_tendsto ht)).rexp
  rw [Real.rpow_two,exp_zero,mul_one] at hx
  exact hx.congr' ((ha'.and hb).mono fun i hi => (effective_ratio hi.1 hi.2).symm)

theorem ratio_tendsto (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 ≤ β i)
    (h : Tendsto (fun i => effective (α i) (β i)) l (𝓝 k)) :
    Tendsto (fun i => β i/(2-α i)) l (𝓝 (√(k/2))) := by
  obtain ⟨ha,ha'⟩ := tendsto_nhdsWithin_iff.mp ht
  have hx := (h.div (ha.mul (smallScale_tendsto.comp (tau_tendsto ht)).rexp)
    (by positivity)).rpow (ha.inv₀ (by norm_num)) (Or.inr (by norm_num))
  rw [exp_zero,mul_one,← one_div (2:ℝ),← Real.sqrt_eq_rpow] at hx
  refine hx.congr' ?_
  filter_upwards [ha.eventually_const_lt (by norm_num : (0:ℝ) < 2),ha',hb] with i hi ht' hb'
  exact (ratio_effective hi ht' hb').symm

theorem ratio_iff_effective (ht : Tendsto α l (𝓝[<] 2)) (hb : ∀ᶠ i in l, 0 ≤ β i)
    (hk : 0 ≤ k) :
    Tendsto (fun i => β i/(2-α i)) l (𝓝 (√(k/2))) ↔
      Tendsto (fun i => effective (α i) (β i)) l (𝓝 k) := by
  refine ⟨fun h => ?_,ratio_tendsto ht hb⟩
  simpa only [Real.sq_sqrt (show 0 ≤ k/2 by positivity),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using effective_tendsto ht hb h

end Limits
end NonlinearEW.Positive
