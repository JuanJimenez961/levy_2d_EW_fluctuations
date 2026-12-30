import NonlinearEW.StrongSpaceWhite

/-!
# Exact infinite trace of the localized two-dimensional heat input at the endpoint
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat evolve
variable {t r : ℝ} {φ : Cutoff Space2}

lemma pole_infinite (ht : 0 < t) :
    (∫⁻ v in Ioo 0 t, ENNReal.ofReal v⁻¹) = ∞ := by
  by_contra h
  have hm : IntegrableOn (fun v : ℝ => v⁻¹) (Ioo 0 t) := by
    refine ⟨(measurable_id.inv).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr h)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (inv_pos.mpr hv.1).le
  have hn := intervalIntegral.integrableOn_Ioo_rpow_iff (s:=(-1:ℝ)) ht
  simp only [Real.rpow_neg_one,lt_self_iff_false] at hn
  exact hn.mp hm

lemma slice_trace (φ : Cutoff Space2) (ht : 0 < t) (x : Space2) :
    (∫⁻ y : Space 2, ‖slice φ t (toPlane y) x‖ₑ ^ 2) =
      ‖φ.val x‖ₑ^2 * (Positive.heatUnit * ENNReal.ofReal t⁻¹) := by
  have h (y) : ‖slice φ t (toPlane y) x‖ₑ =
      ‖φ.val x‖ₑ * heat t y x.ofLp := by
    rw [← ofReal_norm,slice_norm,ENNReal.ofReal_mul (abs_nonneg _),Real.eNorm_eq_ofReal_abs]
    exact congrArg _ (ENNReal.ofReal_toReal (heat_ne_top t y x.ofLp))
  simp_rw [h,mul_pow,Positive.heat_square ht,Positive.halfHeat]
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_const_mul' _ _
    (by unfold Positive.heatUnit; finiteness),Positive.heat_mass_left (half_pos ht),mul_one]

lemma profile_trace (φ : Cutoff Space2) (t : ℝ) (x : Space2) :
    (∫⁻ q, ‖profile φ t q x‖ₑ ^ 2) =
      ‖φ.val x‖ₑ^2 * (Positive.heatUnit * ∫⁻ v in Ioo 0 t, ENNReal.ofReal v⁻¹) := by
  have hm : Measurable fun q => ‖profile φ t q x‖ₑ ^ 2 :=
    ((profile_meas φ t).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const _
  rw [show (volume : Measure (SpaceTime 2)) = volume.prod volume from rfl,
    lintegral_prod _ hm.aemeasurable,
    ←Positive.reflect_interval t (f:=fun v => ENNReal.ofReal v⁻¹) (by fun_prop),
    ←lintegral_const_mul' _ _ (by unfold Positive.heatUnit; finiteness),
    ←lintegral_const_mul' _ _ (by finiteness),←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo 0 t
  · simp only [profile,ite_eq_left hs,indicator_of_mem hs]
    exact slice_trace φ (sub_pos.mpr hs.2) x
  · simp [profile,hs]

lemma infinite_trace (ht : 0 < t) (hφ : ∃ x, φ.val x ≠ 0) :
    (∫⁻ z, ∫⁻ x, ‖profile φ t z x‖ₑ ^ 2) = ∞ := by
  have hm : Measurable (uncurry fun z x => ‖profile φ t z x‖ₑ ^ 2) :=
    (profile_meas φ t).eNorm.pow_const _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [profile_trace,pole_infinite ht]
  have hu : 0 < Positive.heatUnit := by unfold Positive.heatUnit; positivity
  have hp : 0 < ∫⁻ x, ‖φ.val x‖ₑ ^ 2 := by
    have hc := φ.smooth.continuous.eNorm
    rw [lintegral_pos_iff_support (hc.measurable.pow_const _)]
    refine (isOpen_ne_fun ((ENNReal.continuous_pow 2).comp hc)
      (continuous_const (y:=(0:ℝ≥0∞)))).measure_pos volume ?_
    obtain ⟨x,hx⟩ := hφ
    exact ⟨x,pow_ne_zero _ (eNorm_ne_zero.mpr hx)⟩
  rw [ENNReal.mul_top hu.ne',lintegral_mul_const _ (φ.smooth.continuous.measurable.eNorm.pow_const _),
    ENNReal.mul_top hp.ne']

end NonlinearEW.StrongSpace
