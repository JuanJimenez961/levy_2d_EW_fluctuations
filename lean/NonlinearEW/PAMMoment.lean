import NonlinearEW.Profile

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- The contraction factor in pth powers on the time interval [0,T]. -/
def cost (α β p T : ℝ) :=
  4 * (α * β^p * (cutHeight β)^(p-α) / (p-α)) * (heatChaosHp 2 p * T^(2-p) / (2-p))

theorem cost_nn (ha : 1<α) (hb : 0≤β) (hp : α<p) (hp2 : p<2) (hT : 0≤T) :
    0 ≤ cost α β p T := by
  have h0 := zero_lt_one.trans ha
  unfold cost
  positivity [height_pos β, sub_pos.mpr hp, sub_pos.mpr hp2, heatChaosHp_pos (d:=2) (h0.trans hp)]

theorem step (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a)
    (hp : α<p) (hp2 : p<2)
    {F : SpaceTime 2 → Measure (Atom (Space 2)) → ℝ} (hm : Measurable (uncurry F))
    (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T)
    (hpr : IsPredictableFun (fieldLink (weight β a (cutHeight β)) 0 q F))
    (hi : (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β a (cutHeight β)) 0 q F z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞)
    {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hpre : ∀ u : SpaceTime 2, 0≤u.1 → u.1≤T → (∫⁻ ω, ‖F u (N ω)‖ₑ^p ∂P) ≤ B) :
    (∫⁻ ω, ‖compInt (fieldLink (weight β a (cutHeight β)) 0 q F) (intensity 2 α) (N ω)‖ₑ^p ∂P) ≤
         ENNReal.ofReal (cost α β p T) * B := by
  have hα0 := zero_lt_one.trans hα
  have hp0 := hα0.trans hp
  have hT := hq.trans ht
  have hp' := sub_pos.mpr hp2
  have hK : 0≤ α*β^p*(cutHeight β)^(p-α)/(p-α) := by positivity [height_pos β, sub_pos.mpr hp]
  have hmark := lintegral_weight_rpow_le (b:=cutHeight β) hα0.le hβ ha.le hp
  have h := compInt_uniform (meckeOn_of_satisfiesMecke hN univ)
    (measurable_fieldLink (measurable_weight _ _ _) _ _ hm) hpr hi (hα.trans hp) hp2
  refine h.trans ((mul_le_mul' le_rfl (lintegral_fieldLink_le (measurable_weight β a (cutHeight β))
      0 q hm hp0)).trans ?_)
  unfold cost
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 4 = 4 by norm_num, mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' hmark ?_)
  calc
    _ ≤ ∫⁻ s in Ioo (0:ℝ) q.1, ∫⁻ y, heat (q.1-s) q.2 y^p * B := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact lintegral_mono fun y => mul_le_mul' le_rfl (hpre (s,y) hs.1.le (hs.2.le.trans ht))
    _ ≤ _ := by
      simp_rw [lintegral_mul_const' _ _ hB]
      have he : heatChaosGamma 2 p = 2-p := by unfold heatChaosGamma; push_cast; ring
      rw [lintegral_heat_pow_flat hp0 (by rwa [he]) hq, he]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hq ht hp'.le) (heatChaosHp_pos hp0).le) hp'.le)) le_rfl

variable (m : Profile)

def peak (m : Profile) (α β a p T : ℝ) (N : Kernel Ω (Atom (Space 2))) (P : Measure Ω) :=
  ⨆ q : {q : SpaceTime 2 // q.1 ∈ Icc 0 T}, ∫⁻ ω, m.band α β a (N ω) q.val ^ p ∂P

theorem peak_finite (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (T : ℝ) :
    peak m α β a p T N P ≠ ∞ := by
  have hα0 := zero_lt_one.trans hα
  have hp0 := hα0.trans hp
  have hpd : (↑(2:ℕ):ℝ)*(p-1)/2 < 1 := by push_cast; linarith
  let k := α * β^p * (cutHeight β)^(p-α) / (p-α)
  have hk : 0 ≤ k := by unfold k; positivity [height_pos β, sub_pos.mpr hp]
  have hmark := lintegral_weight_rpow_le (b:=cutHeight β) hα0.le hβ ha.le hp
  let rate := momentRate 2 (p-1) k
  have hr : 0 < rate := momentRate_pos hk hpd
  have hd : (ENNReal.ofReal m.size)^p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hd
    (b := ENNReal.ofReal (2 * Real.exp (rate*T))) ENNReal.ofReal_ne_top) (iSup_le ?_)
  intro q
  have hraw := lintegral_sol_heat_rpow_le hN (measurable_weight β a (cutHeight β))
    (mass_nonneg hα hβ ha ha1) (lintegral_weight hα hβ ha ha1)
    (θ:=p-1) (by linarith) (by linarith) hpd hk
    (by simpa [show 1+(p-1)=p by ring] using hmark) q.val q.property.1
  rw [show 1+(p-1)=p by ring] at hraw
  have hmono : momentRate 2 (p-1) k * q.val.1 ≤ rate*T :=
    mul_le_mul_of_nonneg_left q.property.2 hr.le
  refine le_trans ?_ (mul_le_mul' le_rfl (hraw.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono)
      (by norm_num)))))
  rw [← lintegral_const_mul' _ _ hd]
  apply lintegral_mono
  intro ω
  exact (ENNReal.rpow_le_rpow (m.sol_dom _ _ _ _ q.property.1) hp0.le).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)


/-- Centered pth moment with the previously defined uniform bound on the right. -/
theorem centered_step (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (q : SpaceTime 2) (hq : 0≤q.1) (ht : q.1≤T) :
    (∫⁻ ω, ‖(m.band α β a (N ω) q).toReal - m.real q‖ₑ^p ∂P) ≤
     ENNReal.ofReal (cost α β p T) * peak m α β a p T N P := by
  let U := profileVersion α (weight β a (cutHeight β)) 0 m.val (mass α β a (cutHeight β))
  have hU : Measurable (uncurry U) := measurable_profileVersion _ (measurable_weight _ _ _)
    _ _ m.heatFlow.measurable
  have hmr := mass_nonneg hα hβ ha ha1
  have hml := lintegral_weight hα hβ ha ha1
  have he := ae_compInt_profile hN (measurable_weight _ _ _) m.heatFlow hmr hml q hq (m.finite _ hq)
  unfold Profile.band Profile.real
  rw [← lintegral_congr_ae (he.mono (fun ω h => congrArg (fun v : ℝ => ‖v‖ₑ^p) h))]
  refine step hN hα hβ ha hp hp2 hU q hq ht
    (isPredictableFun_fieldLink _ _ _ (profileVersion_add_dirac _ _ _ _ _))
    (lintegral_fieldLink_profile_ne_top hN (measurable_weight _ _ _) m.heatFlow hmr hml q
      (m.finite _ hq)) (peak_finite m hN hα hβ ha ha1 hp hp2 T) ?_
  intro u hu hut
  refine le_trans ?_ (le_iSup (fun z : {z : SpaceTime 2 // z.1 ∈ Icc 0 T} =>
    ∫⁻ ω, m.band α β a (N ω) z.val ^ p ∂P) ⟨u,hu,hut⟩)
  apply lintegral_mono_ae
  filter_upwards [ae_finitize_eq hN] with ω h
  simp only [U,profileVersion,h,Profile.band,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (zero_lt_one.trans (hα.trans hp)).le


theorem band_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (q : SpaceTime 2) (hq : 0≤q.1) :
    ∫⁻ ω, m.band α β a (N ω) q ∂P = m.val q :=
  lintegral_sol heat _ 0 _ hN isTransitionDensity_heat (measurable_weight β a (cutHeight β)) m.heatFlow
    (mass_nonneg hα hβ ha ha1) (lintegral_weight hα hβ ha ha1) q hq

set_option maxHeartbeats 500000 in
theorem band_finite (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (q : SpaceTime 2) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, m.band α β a (N ω) q < ∞ :=
  by
    have hm : Measurable (fun ω => m.band α β a (N ω) q) := by
      have he := (m.band_meas (N:=N) (α:=α) (β:=β) (a:=a)).comp
        (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
      exact he
    refine ae_lt_top hm ?_
    rw [band_mean m hN hα hβ ha ha1 q hq]
    exact m.finite q hq

lemma sub_power_bound (x y : ℝ) (h1 : 1≤p) (h2 : p≤2) :
    ‖x+y‖ₑ^p ≤ 2 * (‖x‖ₑ^p + ‖y‖ₑ^p) := by
  apply (ENNReal.rpow_le_rpow (eNorm_add_le x y) (zero_le_one.trans h1)).trans
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ h1).trans (mul_le_mul' ?_ le_rfl)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (show p-1≤1 by linarith)).trans_eq (ENNReal.rpow_one _)

lemma absorb {S z A : ℝ≥0∞} (hS : S ≠ ∞) (hz : z ≤ ENNReal.ofReal (1/4))
    (h : S ≤ 2 * (z * S + A)) : S ≤ 4 * A := by
  by_cases ht : A = ∞
  · simp [ht]
  have hzf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
  have hv := ENNReal.toReal_mono (by finiteness : 2*(z*S+A) ≠ ∞) h
  have hu := ENNReal.toReal_le_of_le_ofReal (by norm_num : (0:ℝ)≤ 1/4) hz
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top hzf hS) ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at hv
  rw [← ENNReal.toReal_le_toReal hS (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hu (ENNReal.toReal_nonneg (a := S))]

/-- The upper cutoff has a uniform moment bound for every bounded profile. -/
theorem peak_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (hp : α<p) (hp2 : p<2) (hc : cost α β p T ≤ 1/4) :
    peak m α β a p T N P ≤ 4 * (ENNReal.ofReal m.size)^p := by
  apply absorb (peak_finite m hN hα hβ ha ha1 hp hp2 T) (ENNReal.ofReal_le_ofReal hc)
  refine iSup_le fun z => ?_
  let q := z.val
  let F := fun ω => (m.band α β a (N ω) q).toReal - m.real q
  let A := (ENNReal.ofReal m.size)^p
  have hm : Measurable F := (m.band_meas.comp
    (show Measurable fun ω : Ω => (q,ω) by fun_prop)).ennreal_toReal.sub_const _
  have hp0 := zero_lt_one.trans (hα.trans hp)
  refine le_trans (b := ∫⁻ ω, 2 * (‖F ω‖ₑ^p + A) ∂P) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [band_finite m hN hα hβ ha ha1 q z.property.1] with ω hω
    have hw := sub_power_bound (F ω) (m.real q) (hα.trans hp).le hp2.le
    have he : F ω + m.real q = (m.band α β a (N ω) q).toReal := sub_add_cancel _ _
    rw [he,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hω.ne] at hw
    refine hw.trans (mul_le_mul' le_rfl (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ hp0.le)))
    rw [Profile.real, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans (m.bound q z.property.1)
  · rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_add_left (show Measurable (fun ω => ‖F ω‖ₑ^p) from hm.eNorm.pow_const p),
      lintegral_const, measure_univ, mul_one]
    exact mul_le_mul' le_rfl (add_le_add
      (centered_step m hN hα hβ ha ha1 hp hp2 q z.property.1 z.property.2) le_rfl)

end White
end NonlinearEW
