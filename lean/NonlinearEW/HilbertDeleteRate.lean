import NonlinearEW.HilbertDelete
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Vanishing normalized deletion error

For every fixed exponent e strictly below two, the estimate is uniform
in the lower cutoff along weak-coupling rows. In particular it applies
even when the coupling tends to zero faster than any power of 2-α.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sobolev.High
open NonlinearEW.White

variable {α β e T : ℝ}

lemma small_eq (hβ : 0 < β) (h₁ : β ≤ 1) (α p : ℝ) :
    smallMoment α β p = strength α β / (p-α) := by
  rw [smallMoment,mul_assoc α,mark_eq hβ h₁,strength]

lemma large_eq (hβ : 0 < β) (h₁ : β ≤ 1) (α e : ℝ) :
    largeMoment α β e = strength α β / (α-e) := by
  rw [largeMoment,mul_assoc α,mark_eq hβ h₁,strength]

lemma bridge_eq (hβ : 0 < β) (h₁ : β ≤ 1) (h₂ : α < 2) :
    8 * smallMoment α β (mid α) * Real.Gamma (2-mid α) =
      32 * g α (strength α β) * Real.Gamma (2-mid α+1) := by
  have h := sub_pos.mpr (mid_right h₂)
  rw [Real.Gamma_add_one h.ne',small_eq hβ h₁,g,
    show mid α-α = (2-α)/2 by unfold mid; ring,
    show 2-mid α = (2-α)/2 by unfold mid; ring]
  have ht := sub_pos.mpr h₂
  field_simp
  ring

def normalizedDeletion (α β e T : ℝ) := deletion α β e T / (fluctScale α β)^e

lemma deletion_normalized (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (h₁ : β ≤ 1) (e T : ℝ) :
    normalizedDeletion α β e T =
      (2-α) * (fluctScale α β)^(α-e) *
        (budget e T / (α-e) + (1+e) * (T/(α-1)) * 4) := by
  have h := fluctScale_pos hα h₂ hβ
  have hs : (fluctScale α β)^α = strength α β / (2-α) :=
    scale_pow hα h₂ (strength_pos hα hβ).le
  have he : (2-α) * (fluctScale α β)^α = strength α β := by
    rw [hs,mul_div_cancel₀ _ (sub_pos.mpr h₂).ne']
  rw [normalizedDeletion,deletion,large_eq hβ h₁,mass_eq hβ h₁,← he,Real.rpow_sub h]
  ring

structure Admissible (α β e T : ℝ) : Prop where
  exponent : e < α
  cost_small : cost α β (mid α) T ≤ 1/4
  bridge_small : 8 * smallMoment α β (mid α) * Real.Gamma (2-mid α) ≤ 1
  large_small : largeMoment α β e * budget e T ≤ 4

section Limits

variable {α β : ℕ → ℝ}
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include ha h₂ hβ h hg

lemma admissible_eventually (he : e < 2) (hT : 0 < T) :
    ∀ᶠ n in atTop, Admissible (α n) (β n) e T := by
  have hs := strength_limit h₂ h hg
  have hb := beta_small ha hs
  have hmid : Tendsto (fun n => mid (α n)) atTop (𝓝 2) := by
    simpa [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hΓ : Tendsto (fun n => Real.Gamma (2-mid (α n)+1)) atTop (𝓝 1) := by
    have hv := (hmid.const_sub 2).add_const 1
    rw [sub_self,zero_add] at hv
    have hh : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma (by intro m; linarith [(Nat.cast_nonneg (α:=ℝ) m)])).continuousAt
    simpa only [Real.Gamma_one,comp_def] using hh.tendsto.comp hv
  have h₁ := cost_limit ha h₂ hβ h hT hg
  have h₃ := (hg.const_mul 32).mul hΓ
  have h₄ := (hs.div (h.sub_const e) (sub_pos.mpr he).ne').mul_const (budget e T)
  rw [mul_zero] at h₁
  rw [mul_zero,zero_mul] at h₃
  rw [zero_div,zero_mul] at h₄
  filter_upwards [hb,h.eventually (lt_mem_nhds he),h₁.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 1/4)),h₃.eventually (gt_mem_nhds zero_lt_one),
    h₄.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<4))] with n hn he' hc hs' hl
  refine ⟨he',hc.le,?_,?_⟩
  · rw [bridge_eq (hβ n) hn (h₂ n)]
    exact hs'.le
  · rw [large_eq (hβ n) hn]
    exact hl.le

theorem normalizedDeletion_limit (he : e < 2) (T : ℝ) :
    Tendsto (fun n => normalizedDeletion (α n) (β n) e T) atTop (𝓝 0) := by
  have hb := beta_small ha (strength_limit h₂ h hg)
  have hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0) := scale_limit h₂ h hg
  have h₁ := (h.const_sub 2).mul (hs.rpow (h.sub_const e) (Or.inr (sub_pos.mpr he)))
  have h₂' := (tendsto_const_nhds (x := budget e T)).div (h.sub_const e) (sub_pos.mpr he).ne'
  have h₃ := (((tendsto_const_nhds (x := T)).div (h.sub_const 1)
    (by norm_num)).const_mul (1+e)).mul_const 4
  have hu := h₁.mul (h₂'.add h₃)
  rw [sub_self,zero_mul,zero_mul] at hu
  apply hu.congr'
  filter_upwards [hb] with n hn
  exact (deletion_normalized (ha n) (h₂ n) (hβ n) hn e T).symm

end Limits

end NonlinearEW.Sobolev.High
