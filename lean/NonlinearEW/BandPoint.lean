import NonlinearEW.MildBridge

/-! The finite-band estimate before the lower cutoff is removed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Flat
open White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T : ℝ}

private theorem half_absorb {S z : ℝ≥0∞} (hS : S ≠ ∞) (hp₂ : p ≤ 2)
    (hz : z ≤ ENNReal.ofReal (1/4))
    (h : S ≤ 2^(p-1) * (z*S + 1)) : S ≤ 2^p := by
  have h2 : (2:ℝ≥0∞)^(p-1) * 2 = 2^p := by
    conv_lhs => rhs; rw [← ENNReal.rpow_one 2]
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), sub_add_cancel]
  have hb : (2:ℝ≥0∞)^(p-1) ≤ 2 :=
    (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (show p-1≤1 by linarith)).trans_eq
      (ENNReal.rpow_one 2)
  have he : (2:ℝ≥0∞)^(p-1) * 2 * z ≤ 1 := by
    refine (mul_le_mul' (mul_le_mul' hb le_rfl) hz).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        ← mul_div_assoc, mul_one, ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  apply ENNReal.le_of_add_le_add_left hS
  calc
    S + S ≤ 2^(p-1) * (z*S + 1) + 2^(p-1) * (z*S + 1) := add_le_add h h
    _ = 2^(p-1) * 2 * z * S + 2^p := by rw [← h2]; ring
    _ ≤ 1 * S + 2^p := add_le_add (mul_le_mul' he le_rfl) le_rfl
    _ = _ := by rw [one_mul]

theorem band_peak (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4) :
    peak Profile.flat α β a p T N P ≤ 2^p := by
  let m := Profile.flat
  apply half_absorb (peak_finite m hN hα hβ ha ha1 hp hp2 T) hp2.le
    (ENNReal.ofReal_le_ofReal hc)
  refine iSup_le fun z => ?_
  let q := z.val
  let F := fun ω => (m.band α β a (N ω) q).toReal - m.real q
  have hm : Measurable F := (m.band_meas.comp
    (show Measurable fun ω : Ω => (q,ω) by fun_prop)).ennreal_toReal.sub_const _
  have hp0 := zero_lt_one.trans (hα.trans hp)
  refine le_trans (b := ∫⁻ ω, (2:ℝ≥0∞)^(p-1) * (‖F ω‖ₑ^p + 1) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [band_finite m hN hα hβ ha ha1 q z.property.1] with ω hω
    have h1 : m.real q = 1 := by simp [m,Profile.real,Profile.flat]
    have he : F ω + 1 = (m.band α β a (N ω) q).toReal := by
      unfold F
      rw [h1, sub_add_cancel]
    have hw := (ENNReal.rpow_le_rpow (eNorm_add_le (F ω) 1) hp0.le).trans
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (hα.trans hp).le)
    rw [he,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hω.ne,
      eNorm_one, ENNReal.one_rpow] at hw
    exact hw
  · rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
        ENNReal.ofNat_ne_top),
      lintegral_add_left (show Measurable (fun ω => ‖F ω‖ₑ^p) from hm.eNorm.pow_const p),
      lintegral_const, measure_univ, mul_one]
    exact mul_le_mul' le_rfl (add_le_add
      (centered_step m hN hα hβ ha ha1 hp hp2 q z.property.1 z.property.2) le_rfl)

/-- The factor is 2^p in the centered moment, uniformly over lower cutoffs and points. -/
theorem band_point (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4)
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ‖(Profile.flat.band α β a (N ω) q).toReal - 1‖ₑ^p ∂P) ≤
        2^p * ENNReal.ofReal (cost α β p T) := by
  rw [mul_comm]
  have h := centered_step Profile.flat hN hα hβ ha ha1 hp hp2 q hq ht
  rw [show Profile.flat.real q = 1 by simp [Profile.real, Profile.flat]] at h
  exact h.trans (mul_le_mul' le_rfl (band_peak hN hα hβ ha ha1 hp hp2 hc))

end NonlinearEW.Flat
