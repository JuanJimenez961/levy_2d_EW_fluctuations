import NonlinearEW.SharpSecondThin
import NonlinearEW.SharpSecondVariance

/-!
# Exact mark mass on the thin window
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)
namespace Thin

variable {d r : ℝ}

def markMass (α a : ℝ) := noiseScale α^2 * (α/(2-α) * a^(2-α))

lemma markMass_zero (h₂ : α < 2) : Tendsto (markMass α) (𝓝[>] 0) (𝓝 0) := by
  have h := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left
    nhdsWithin_le_nhds).rpow_const (p:=2-α) (Or.inr (sub_pos.mpr h₂).le)
  rw [Real.zero_rpow (sub_pos.mpr h₂).ne'] at h
  simpa only [mul_zero] using! (h.const_mul (α/(2-α))).const_mul (noiseScale α^2)

lemma markMass_eq (hα : 1 < α) (h₂ : α < 2) (hM : 0 ≤ M) :
    markMass α (M * Stein.cutoff α) = M ^ (2-α) := by
  have he := Stein.inverse_power hα h₂ 2
  rw [Nat.cast_ofNat] at he
  have hp := zero_lt_one.trans hα
  have ht := sub_pos.mpr h₂
  rw [markMass,Real.mul_rpow hM (cutoff_pos hα h₂).le]
  calc
    _ = (noiseScale α^2 * Stein.cutoff α^(2-α)) * (α/(2-α)) * M^(2-α) := by ring
    _ = _ := by rw [he]; field_simp

lemma markMass_level (hα : 1 < α) (h₂ : α < 2) :
    markMass α (level α) = Real.exp (-2) := by
  rw [level,markMass_eq hα h₂ (ceiling_pos α).le,ceiling,←Real.exp_mul,
    div_mul_cancel₀ _ (sub_pos.mpr h₂).ne']

lemma mark_split (α : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (z : ℝ) :
    mark α a b z ^ 2 = Stein.low α b 2 z - Stein.low α a 2 z := by
  unfold mark Stein.low
  by_cases h : z ∈ Ioc a b
  · rw [indicator_of_mem h,indicator_of_mem (show z ∈ Ioc 0 b from ⟨ha.trans_lt h.1,h.2⟩),
      indicator_of_notMem (show z ∉ Ioc 0 a from fun ha' => not_lt.mpr ha'.2 h.1),sub_zero,mul_pow]
  · have he : z ∈ Ioc 0 b ↔ z ∈ Ioc 0 a :=
      ⟨fun hz => ⟨hz.1,le_of_not_gt fun h' => h ⟨h',hz.2⟩⟩,fun hz => ⟨hz.1,hz.2.trans hb⟩⟩
    simp [indicator,he,h]

lemma mark_square (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b) :
    Integrable (fun m => mark α a b m ^ 2) (levyMeasure α) ∧
    (∫ m, mark α a b m ^ 2 ∂levyMeasure α) = markMass α b - markMass α a := by
  have h₁ := Stein.low_moment (n:=2) hα h₂ (ha.trans_le hb) (by simpa)
  have h₂' := Stein.low_moment (n:=2) hα h₂ ha (by simpa)
  simp_rw [mark_split α ha.le hb]
  refine ⟨h₁.1.sub h₂'.1,?_⟩
  rw [integral_sub h₁.1 h₂'.1,h₁.2,h₂'.2,Nat.cast_ofNat]
  rfl

def markFloor := Real.exp (-2) / 2

lemma markFloor_pos : 0 < markFloor := half_pos (Real.exp_pos _)

lemma mark_floor (hα : 1 < α) (h₂ : α < 2) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a ≤ level α ∧
      markFloor ≤ ∫ m, mark α a (level α) m ^ 2 ∂levyMeasure α := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (level_pos hα h₂)),(markMass_zero h₂).eventually
      (gt_mem_nhds markFloor_pos)] with a ha hb hc
  change 0 < a at ha
  change a < level α at hb
  change markMass α a < markFloor at hc
  refine ⟨ha,hb.le,?_⟩
  rw [(mark_square hα h₂ ha hb.le).2, markMass_level hα h₂]
  unfold markFloor at *
  linarith


end Thin

end NonlinearEW.Sharp
