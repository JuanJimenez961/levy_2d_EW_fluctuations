import NonlinearEW.SharpSecondTangent

/-!
# Pointwise control uniform over every sub-band below the reference height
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

variable {F : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}

/-- A pth moment for a single heat link, with the upper level enlarged in
the deterministic bound only. -/
lemma heat_step (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hm : Measurable (uncurry F))
    (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T)
    (hi : First N P α (fieldLink (weight β a b) 0 r F))
    (hB : B ≠ ∞)
    (hf : ∀ u : SpaceTime 2, 0 ≤ u.1 → u.1 ≤ T → (∫⁻ ω, ‖F u (N ω)‖ₑ^p ∂P) ≤ B) :
    (∫⁻ ω, ‖compInt (fieldLink (weight β a b) 0 r F) (intensity 2 α) (N ω)‖ₑ^p ∂P) ≤
      ENNReal.ofReal (cost α β p T) * B := by
  have hα₀ := zero_lt_one.trans hα
  have hp₀ := hα₀.trans hp
  have hT := hr.trans ht
  have ht' := sub_pos.mpr hp₂
  have hk : 0 ≤ α*β^p*(cutHeight β)^(p-α)/(p-α) := by
    positivity [height_pos β,sub_pos.mpr hp]
  have hw := measurable_weight β a b
  have h₁ := compInt_uniform (meckeOn_of_satisfiesMecke hN univ) hi.meas hi.pred hi.finite
    (hα.trans hp) hp₂
  refine h₁.trans ((mul_le_mul' le_rfl (lintegral_fieldLink_le hw 0 r hm hp₀)).trans ?_)
  unfold cost
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 4 = 4 by norm_num,mul_assoc,mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ ?_)
  · refine (lintegral_weight_rpow_le hα₀.le hβ ha.le hp).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hp).le))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.le.trans hb) hmax
      (sub_pos.mpr hp).le) (by positivity)
  calc
    _ ≤ ∫⁻ s in Ioo (0:ℝ) r.1, ∫⁻ y, heat (r.1 - s) r.2 y ^ p * B := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact lintegral_mono fun y => mul_le_mul' le_rfl (hf (s,y) hs.1.le (hs.2.le.trans ht))
    _ ≤ _ := by
      simp_rw [lintegral_mul_const' _ _ hB]
      have he : heatChaosGamma 2 p = 2-p := by unfold heatChaosGamma; push_cast; ring
      rw [lintegral_heat_pow_flat hp₀ (by rwa [he]) hr,he]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr ht ht'.le)
          (heatChaosHp_pos hp₀).le) ht'.le)) le_rfl

lemma pre_moment (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hp : α < p) (hp₂ : p < 2) (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖pre α β a b r (N ω)‖ₑ^p ∂P) ≤
      ENNReal.ofReal (2 * Real.exp (Cutoff.rate α β b p * T)) := by
  have h := Cutoff.moment_bound flat hN hα hβ ha hb hp hp₂ r hr
  rw [show flat.size = 1 from rfl,Real.one_rpow,ENNReal.ofReal_one,one_mul] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht
      (Cutoff.rate_pos hα hβ (ha.le.trans hb) hp hp₂).le)) (by norm_num)))

def peak (N : Kernel Ω Z) (P : Measure Ω) (α β a b p T : ℝ) :=
  ⨆ r : {r : SpaceTime 2 // r.1 ∈ Icc 0 T}, ∫⁻ ω, ‖pre α β a b r.val (N ω)‖ₑ ^ p ∂P

lemma peak_finite (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hp : α < p) (hp₂ : p < 2) (T : ℝ) :
    peak N P α β a b p T ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iSup_le fun r => pre_moment hN hα hβ ha hb hp hp₂ r.val r.property.1 r.property.2)

lemma pre_step (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2)
    (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖pre α β a b r (N ω) - 1‖ₑ^p ∂P) ≤
      ENNReal.ofReal (cost α β p T) * peak N P α β a b p T := by
  rw [lintegral_congr_ae ((field_ae hN hα hβ ha hb hr).mono
    (fun _ h => congrArg (fun x : ℝ => ‖x‖ₑ^p) h))]
  refine heat_step hN hα hβ ha hb hmax hp hp₂ (pre_meas _ _ _ _) r hr ht
    (field_first hN hα hβ ha hb r) (peak_finite hN hα hβ ha hb hp hp₂ T) ?_
  exact fun u hu ht => le_iSup (fun r : {r : SpaceTime 2 // r.1 ∈ Icc 0 T} =>
    ∫⁻ ω, ‖pre α β a b r.val (N ω)‖ₑ ^ p ∂P) ⟨u,hu,ht⟩

lemma peak_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hc : cost α β p T ≤ 1/4) :
    peak N P α β a b p T ≤ 4 := by
  rw [← mul_one (4:ℝ≥0∞)]
  apply absorb (peak_finite hN hα hβ ha hb hp hp₂ T) (ENNReal.ofReal_le_ofReal hc)
  refine iSup_le fun r => ?_
  let f := fun ω => pre α β a b r.val (N ω) - 1
  have hm' := (pre_meas α β a b).comp
    (show Measurable fun ω : Ω => (r.val,N ω) from measurable_const.prodMk N.measurable)
  have hm : Measurable f := hm'.sub_const _
  refine le_trans (b := ∫⁻ ω, 2 * (‖f ω‖ₑ^p + 1) ∂P) ?_ ?_
  · apply lintegral_mono
    intro ω
    have h := sub_power_bound (f ω) 1 (hα.trans hp).le hp₂.le
    simpa only [f,sub_add_cancel,eNorm_one,ENNReal.one_rpow] using h
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_add_left (show Measurable (fun ω => ‖f ω‖ₑ^p) from hm.eNorm.pow_const p),
      lintegral_const,measure_univ,mul_one]
    exact mul_le_mul' le_rfl (add_le_add
      (pre_step hN hα hβ ha hb hmax hp hp₂ r.val r.property.1 r.property.2) le_rfl)

lemma centered (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hc : cost α β p T ≤ 1/4)
    (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖pre α β a b r (N ω) - 1‖ₑ^p ∂P) ≤ ENNReal.ofReal (cost α β p T) * 4 :=
  (pre_step hN hα hβ ha hb hmax hp hp₂ r hr ht).trans
    (mul_le_mul' le_rfl (peak_bound hN hα hβ ha hb hmax hp hp₂ hc))

end NonlinearEW.Sharp
