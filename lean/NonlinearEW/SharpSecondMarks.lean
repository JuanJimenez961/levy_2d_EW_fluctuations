import NonlinearEW.SharpSecond

/-!
# Moments of the normalized marks up to a prescribed level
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

section
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℝ}

/-- Both the integrability assertion and the numerical p-moment estimate. -/
structure Power (μ : Measure A) (p : ℝ) (f : A → ℝ) (C : ℝ) : Prop where
  integ : Integrable (fun x => |f x| ^ p) μ
  bound : (∫ x, |f x| ^ p ∂μ) ≤ C

namespace Power

lemma of_lintegral (hf : Measurable f) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (h : (∫⁻ x, ‖f x‖ₑ^p ∂μ) ≤ ENNReal.ofReal C) : Power μ p f C := by
  have hm : Measurable (fun x => |f x| ^ p) := hf.norm.pow_const p
  simp_rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp] at h
  constructor
  · refine ⟨hm.aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖|f x|^p‖ₑ ∂μ) < ∞
    simp_rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC h

lemma mono (h : Power μ p f C) (hC : C ≤ M) : Power μ p f M := ⟨h.integ,h.bound.trans hC⟩

lemma nn (h : Power μ p f C) : 0 ≤ C :=
  (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)).trans h.bound

lemma lintegral (h : Power μ p f C) (hp : 0 ≤ p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal C := by
  simp_rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
  rw [← ofReal_integral_eq_lintegral_ofReal h.integ
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal h.bound

end Power
end

lemma cutoff_pos (hα : 1 < α) (h₂ : α < 2) : 0 < Stein.cutoff α :=
  inv_pos.mpr (noiseScale_pos hα h₂)

lemma weight_bound (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hb : b ≤ M * Stein.cutoff α) (hp : α < p) :
    (∫⁻ z, weight (noiseScale α) a b z ^ p ∂levyMeasure α) ≤
      ENNReal.ofReal ((2-α)/(p-α) * M^(p-α)) := by
  have h₀ := zero_lt_one.trans hα
  have hn := noiseScale_pos hα h₂
  have hd := sub_pos.mpr hp
  by_cases hb₀ : 0 ≤ b
  · refine (lintegral_weight_rpow_le h₀.le hn.le ha hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : noiseScale α ^ p * Stein.cutoff α ^ (p-α) = (2-α)/α := by
      rw [Stein.cutoff,Real.inv_rpow hn.le,Real.rpow_sub hn,← noiseScale_pow hα h₂]
      have h := Real.rpow_pos_of_pos hn p
      field_simp
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb₀ hb hd.le)
        (mul_nonneg h₀.le (Real.rpow_nonneg hn.le _))) hd.le).trans_eq ?_
    rw [Real.mul_rpow hM (cutoff_pos hα h₂).le,mul_comm (M ^ (p-α)),
      ← mul_assoc,mul_assoc α,he]
    field_simp
  · have hzero (z : ℝ) : weight (noiseScale α) a b z = 0 :=
      indicator_of_notMem (fun hz : z ∈ Ioc a b => hb₀ (ha.trans (hz.1.le.trans hz.2))) _
    simp [hzero,ENNReal.zero_rpow_of_pos (h₀.trans hp)]

lemma mark_power (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hb : b ≤ M * Stein.cutoff α) (hp : α < p) :
    Power (levyMeasure α) p (mark α a b) ((2-α)/(p-α) * M^(p-α)) := by
  refine Power.of_lintegral (mark_meas _ _ _) (zero_lt_one.trans (hα.trans hp)).le
    (by positivity [sub_pos.mpr h₂,sub_pos.mpr hp]) ?_
  simpa only [mark_enorm hα h₂ ha] using! weight_bound hα h₂ ha hM hb hp

lemma weight_mid (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hb : b ≤ M * Stein.cutoff α) :
    (∫⁻ z, weight (noiseScale α) a b z ^ mid α ∂levyMeasure α) ≤ ENNReal.ofReal (2*M) := by
  have h₀ := zero_le_one.trans hM
  have hp := mid_left h₂
  refine (weight_bound hα h₂ ha h₀ hb hp).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (2-α)/(mid α-α)=2 by
    apply (div_eq_iff (sub_pos.mpr hp).ne').mpr
    unfold mid
    ring]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hM
    (show mid α-α ≤ 1 by unfold mid; linarith)).trans_eq (Real.rpow_one M)) (by norm_num)

lemma mark_le (hα : 1 < α) (h₂ : α < 2) (hM : 0 ≤ M) (hb : b ≤ M * Stein.cutoff α)
    (a z : ℝ) : mark α a b z ≤ M := by
  unfold mark
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz]
    have hs := noiseScale_pos hα h₂
    exact (mul_le_mul_of_nonneg_left (hz.2.trans hb) hs.le).trans_eq
      (by rw [mul_left_comm,Stein.cutoff,mul_inv_cancel₀ hs.ne',mul_one])
  · rwa [indicator_of_notMem hz]

end NonlinearEW.Sharp
