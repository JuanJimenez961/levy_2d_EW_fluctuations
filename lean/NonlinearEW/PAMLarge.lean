import NonlinearEW.PAMRemainder

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


variable (m : Profile)

theorem top_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (q : SpaceTime 2) (hq : 0≤q.1) :
    ∫⁻ ω, m.top α β a (N ω) q ∂P = m.val q :=
  lintegral_sol heat _ 0 _ hN isTransitionDensity_heat (measurable_weightTop β a) m.heatFlow
    (massTop_nonneg hα hβ ha) (lintegral_weightTop hα hβ ha) q hq

theorem top_finite (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (q : SpaceTime 2) (hq : 0≤q.1) :
    ∀ᵐ ω ∂P, m.top α β a (N ω) q < ∞ := by
  have hm : Measurable (fun ω => m.top α β a (N ω) q) := by
    have he := (m.top_meas (N:=N) (α:=α) (β:=β) (a:=a)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (q,ω)))
    exact he
  refine ae_lt_top hm ?_
  rw [top_mean m hN hα hβ ha q hq]
  exact m.finite q hq

theorem real_diff {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ‖x.toReal - y.toReal‖ₑ = (x-y)+(y-x) := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hy h)), neg_sub,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy,
      ENNReal.ofReal_toReal hx, tsub_eq_zero_of_le h, zero_add]
  · rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hx h)),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
      ENNReal.ofReal_toReal hy, tsub_eq_zero_of_le h, add_zero]

/-- Removing marks above b for an arbitrary bounded heat profile. -/
theorem remove_high (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) {b : ℝ} (hb : a≤b)
    (q : SpaceTime 2) (hq : 0≤q.1) :
    (∫⁻ ω, ‖(m.top α β a (N ω) q).toReal -
        (sol heat (weight β a b) 0 m.val (mass α β a b) (N ω) q).toReal‖ₑ ∂P) ≤
        2 * ENNReal.ofReal (massTop α β b * q.1) * m.val q := by
  have h₁ := lintegral_weight hα hβ ha hb
  have h₂ := lintegral_weightTop hα hβ ha
  have h₀ := mass_nonneg hα hβ ha hb
  have hge : mass α β a b ≤ massTop α β a := by
    rw [← mass_add_massTop α β a b]
    exact le_add_of_nonneg_right (massTop_nonneg hα hβ (ha.trans_le hb))
  have hh := lintegral_sol_sub_le heat 0 m.val hN isTransitionDensity_heat
    (measurable_weight β a b) (measurable_weightTop β a) (weight_le_weightTop β a b)
    m.heatFlow h₀ hge h₁ h₂ q hq (m.finite q hq)
  have he : (massTop α β a - mass α β a b) * (q.1-0) = massTop α β b * q.1 := by
    rw [← mass_add_massTop α β a b]
    ring
  have hfin := ae_sol_lt_top heat _ 0 _ hN isTransitionDensity_heat (measurable_weight β a b)
    m.heatFlow h₀ h₁ q hq (m.finite q hq)
  rw [he] at hh
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hh.trans
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl))
  · filter_upwards [top_finite m hN hα hβ ha q hq, hfin] with ω h h'
    exact real_diff h.ne h'.ne
  · linarith [Real.add_one_le_exp (-(massTop α β b * q.1))]

theorem first_link_split (β : ℝ) (ha : a≤cutHeight β) (q : SpaceTime 2) :
    m.firstLink (weightTop β a) q = fun p n =>
      m.firstLink (weight β a (cutHeight β)) q p n + m.firstLink (weightTop β (cutHeight β)) q p n := by
  funext z n
  by_cases h : z.2.2 ≤ cutHeight β
  · have hj : weightTop β a z.2.2 = weight β a (cutHeight β) z.2.2 := by
      simp only [weightTop,weight,Set.indicator,mem_Ioi,mem_Ioc,h,and_true]
    have hk : weightTop β (cutHeight β) z.2.2 = 0 := indicator_of_notMem (not_lt.mpr h : z.2.2 ∉ Ioi (cutHeight β)) _
    simp [Profile.firstLink,fieldLink,link,hj,hk]
  · have h' := ha.trans_lt (not_le.mp h)
    simp [Profile.firstLink,fieldLink,link,weightTop,weight,h,not_le.mp h,h']


theorem first_high (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1<α) (hβ : 0≤β) (ha : 0<a) (ha1 : a≤cutHeight β)
    (q : SpaceTime 2) (hq : 0≤q.1) :
    (∫⁻ ω, ‖m.first α (weightTop β a) (N ω) q -
         m.first α (weight β a (cutHeight β)) (N ω) q‖ₑ ∂P) ≤
      2 * ENNReal.ofReal (massTop α β (cutHeight β) * q.1) * m.val q := by
  let M := meckeOn_of_satisfiesMecke hN univ
  have hW := measurable_weight β a (cutHeight β)
  have hB := measurable_weightTop β (cutHeight β)
  have hL := lintegral_weight hα hβ ha ha1
  have hH := lintegral_weightTop hα hβ (height_pos β)
  have hv := ae_integrable_of_mecke M (first_meas m hW q) (by simp)
    (first_pred m _ q) (first_int m hW hL q hq)
  have hz := ae_integrable_of_mecke M (first_meas m hB q) (by simp)
    (first_pred m _ q) (first_int m hB hH q hq)
  have hb := lintegral_compInt_le M (first_meas m hB q) (by simp) (first_pred m _ q)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (hb.trans ((mul_le_mul' le_rfl (first_mass m hB hH q)).trans_eq ?_))
  · filter_upwards [hv,hz] with ω hv hz
    rw [Profile.first, Profile.first, first_link_split m β ha1, compInt_add hv.1 hz.1 hv.2 hz.2,
      add_sub_cancel_left]
  · rw [ENNReal.ofReal_mul (massTop_nonneg hα hβ (height_pos β))]
    ac_rfl

end White
end NonlinearEW
