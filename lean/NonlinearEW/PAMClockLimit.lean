import NonlinearEW.PAMClock

/-! Removing the exceptional events in the stable heat convolution. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Transport

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
  {α β p γ : ℝ}

theorem link_local (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hβ : 0 ≤ β)
    (hp : α < p) (hp2 : p < 2) (hg : 0 ≤ γ)
    (hgap : γ*(p-α) < 1-(d:ℝ)*(p-1)/2) (q : SpaceTime d) {L : ℝ} (hl : 0 ≤ L) :
    ∀ᵐ ω ∂P, N ω (truncSet q.1 q.2 γ L) = 0 →
      (∫⁻ z in region q, linkValue α β N q z ω ^ p) ≠ ∞ := by
  have hp0 := zero_lt_one.trans (ha.trans hp)
  obtain ⟨A,_,hA,hf⟩ := exists_void_cutoffSolTop_moment hN ha hβ hp hp2 hg hl hgap q.1 q.2
  let E := fun ω => voidInd (truncSet q.1 q.2 γ L) (N ω)
  have he : Measurable E :=
    Measurable.ite ((N.measurable_coe (measurableSet_truncSet _ _ _ _))
      (measurableSet_singleton 0)) measurable_const measurable_const
  have he' (ω) : E ω ≠ ∞ := by unfold E voidInd; split <;> simp
  let F := fun t : SpaceTime d × Ω => E t.2 * linkValue α β N q t.1 t.2 ^ p
  have hm : Measurable F := (he.comp measurable_snd).mul ((link_meas α β N q).pow_const p)
  let ν : Measure (SpaceTime d) := volume.restrict (region q)
  have hfin : (∫⁻ ω, ∫⁻ z, F (z,ω) ∂ν ∂P) ≠ ∞ := by
    rw [lintegral_lintegral_swap (show AEMeasurable (uncurry fun ω z => F (z,ω))
      (P.prod ν) from (hm.comp measurable_swap).aemeasurable)]
    unfold ν
    rw [Measure.volume_eq_prod, region,← setLIntegral_eq_prod
      (show Measurable (fun z => ∫⁻ ω, F (z,ω) ∂P) from hm.lintegral_prod_right')]
    refine ne_top_of_le_ne_top hf.ne (setLIntegral_mono' measurableSet_Ioo ?_)
    intro s hs
    apply lintegral_mono
    intro y
    have hupper := limit_power hN ha hβ hp0 he he' (z:=(s,y)) hs.1.le
      (C:=spatialEnvelope q.2 A (s,y)) (fun a h => hA h _ hs.1.le hs.2.le)
    refine le_trans ?_ (mul_le_mul' (le_refl _) hupper)
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (heat_ne_top _ _ _))]
    apply le_of_eq
    apply lintegral_congr
    intro ω
    dsimp only [F,linkValue]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_left_comm]
  filter_upwards [ae_lt_top hm.lintegral_prod_left' hfin] with ω hw
  intro hz
  simpa only [F,E,voidInd,ite_eq_left hz,one_mul,ν] using hw.ne

theorem link_moment (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hβ : 0 ≤ β)
    (hp : α < p) (hp2 : p < 2) (hg : 0 ≤ γ) (hg' : (d:ℝ) < γ*α)
    (hgap : γ*(p-α) < 1-(d:ℝ)*(p-1)/2) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, (∫⁻ z in region q, linkValue α β N q z ω ^ p) ≠ ∞ := by
  have hh := tendsto_prob_truncSet hN (zero_lt_one.trans ha) q.1 q.2 hg'
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp ?_
  refine ge_of_tendsto hh ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hl
  apply measure_mono_ae
  filter_upwards [link_local hN ha hβ hp hp2 hg hgap q hl] with ω hw
  exact fun hs hz => hs (hw hz)

theorem between {A : Type*} [MeasurableSpace A] {μ : Measure A} {D : A → ℝ≥0∞}
    (hm : Measurable D) (ha : 1 < α) {r : ℝ} (hr : α < r)
    (hj : (∫⁻ z, D z ∂μ) ≠ ∞) (hi : (∫⁻ z, D z ^ r ∂μ) ≠ ∞) :
    (∫⁻ z, D z ^ α ∂μ) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_rpow_interp μ hm ha hr)
  exact ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.mpr hr.le)
      (sub_nonneg.mpr (ha.trans hr).le)) hj)
    (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.mpr ha.le)
      (sub_nonneg.mpr (ha.trans hr).le)) hi)

omit [IsProbabilityMeasure P] in
theorem between_ae {A : Type*} [MeasurableSpace A] (μ : Measure A) (D : A → Ω → ℝ≥0∞)
    (hm : Measurable (uncurry D)) (ha : 1 < α) {r : ℝ} (hr : α < r)
    (hj : ∀ᵐ ω ∂P, (∫⁻ z, D z ω ∂μ) ≠ ∞)
    (hi : ∀ᵐ ω ∂P, (∫⁻ z, D z ω ^ r ∂μ) ≠ ∞) :
    ∀ᵐ ω ∂P, (∫⁻ z, D z ω ^ α ∂μ) ≠ ∞ := by
  filter_upwards [hj,hi] with ω h₁ h₂
  exact between (μ:=μ) (D:=fun z => D z ω)
    (hm.comp (measurable_id.prodMk (measurable_const (a:=ω)))) ha hr h₁ h₂

theorem link_alpha (hN : SatisfiesMecke N P (intensity d α)) (ha : 1 < α) (hb : α < 2)
    (hd : (d:ℝ)*(α-1)/2 < 1) (hβ : 0 ≤ β) (q : SpaceTime d) :
    ∀ᵐ ω ∂P, (∫⁻ z in region q, linkValue α β N q z ω ^ α) ≠ ∞ := by
  obtain ⟨γ,r,r',hg,hg',hr,hr',hr2,hgap,_⟩ := exists_spatial_moment_exponents (d:=d) ha hb hd
  exact between_ae (P:=P) (volume.restrict (region q)) (linkValue α β N q)
    (link_meas α β N q) ha hr (link_first hN ha hb hd hβ q)
    (link_moment hN ha hβ hr (hr'.trans hr2) hg hg' hgap q)

end NonlinearEW.Transport
