import NonlinearEW.OrderedTop

/-!
# Limiting point and transition-density comparison

The estimate uses a common subsequence for the L² approximants and
the positive PAM. The actual solutions continue to live on the original
probability space. No independence between the two limits is imposed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}

omit [IsProbabilityMeasure P] in
lemma integral_bound_in_measure {f g : ℕ → Ω → ℝ} {F H : Ω → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hF : TendstoInMeasure P f atTop F) (hH : TendstoInMeasure P g atTop H)
    (hb : ∀ᶠ n in atTop, (∫⁻ ω, ‖f n ω - g n ω‖ₑ ∂P) ≤ C) :
    (∫⁻ ω, ‖F ω - H ω‖ₑ ∂P) ≤ C := by
  obtain ⟨a,ha,ha'⟩ := hF.exists_seq_tendsto_ae
  obtain ⟨b,hb',hb''⟩ := (hH.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  let r := fun n => a (b n)
  let e := fun n ω => ‖f (r n) ω - g (r n) ω‖ₑ
  have hm (n) : Measurable (e n) := ((hf _).sub (hg _)).eNorm
  have he := lintegral_liminf_le (μ:=P) (u:=atTop) hm
  have hlim : Tendsto r atTop atTop := ha.tendsto_atTop.comp hb'.tendsto_atTop
  refine le_trans (lintegral_mono_ae ?_) (he.trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h:=hlim.eventually hb))))
  filter_upwards [ha',hb''] with ω h₁ h₂
  exact ((h₁.comp hb'.tendsto_atTop).sub h₂).eNorm.liminf_eq.symm.le

lemma inverse_tendsto : Tendsto invLevel atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_invLevel,Eventually.of_forall invLevel_pos⟩

theorem RangeData.point_bound (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume 0 g)
    (hf : ∀ q, 0 ≤ q.1 → g q ≠ ∞) (e : Ends) (x : Fin 2 → ℝ)
    (h₂ : SecondSeries (intensity 2 α) t
      (maskedKernel (weight β 0 L) 0 g (atomChi e (2-α) (β*L) t β) (t,x))) :
    (∫⁻ ω, ‖h₂.value hN ω - full N α β 0 g (t,x) ω‖ₑ ∂P) ≤
      g (t,x) * ENNReal.ofReal (approximationRate e α κ (β*L) T) := by
  let χ := atomChi (X:=Fin 2 → ℝ) e (2-α) (β*L) t β
  let Y := fun k ω => masked α (weight β (invLevel k) L) 0 g χ (t,x) (N ω)
  let X := upperStep N α β 0 g (t,x)
  have hχ : Mask χ := atomChi_mask _ _ _ _ _
  have my (k) : Measurable (Y k) :=
    (measurable_masked (measurable_weight _ _ _) hg.measurable 0 α hχ).comp
      (measurable_const.prodMk N.measurable)
  have mx (k) : Measurable (X k) := (measurable_upper hg.measurable (t,x)).ennreal_toReal
  have hy : TendstoInMeasure P Y atTop (h₂.value hN) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      ((masked_limit hN hg hf h.alpha h.coupling.le h.cutoff hχ (t,x) h.pos.le h₂).comp inverse_tendsto)
  have hx : TendstoInMeasure P X atTop (full N α β 0 g (t,x)) :=
    tendstoInMeasure_of_tendsto_ae (fun k => (mx k).aestronglyMeasurable)
      (upper_ae hN hg h.alpha h.coupling.le h.pos.le (hf _ h.pos.le))
  refine integral_bound_in_measure my mx hy hx ?_
  filter_upwards [tendsto_invLevel.eventually_lt_const h.cutoff] with k hk
  exact h.masked_upper hN hg hf (invLevel_pos k) hk.le e x

theorem point_mean
    (hN : SatisfiesMecke N P (intensity 2 α)) (e : Ends) (x : Fin 2 → ℝ)
    (h₂ : SecondSeries (intensity 2 α) t
      (maskedKernel (weight β 0 L) 0 g (atomChi e (2-α) (β*L) t β) (t,x))) :
    (∫ ω, h₂.value hN ω ∂P) = (g (t,x)).toReal := by
  rw [h₂.mean,maskedKernel,atomChi_zero,one_mul,heatKernel,heatProduct]

end NonlinearEW.Ordered
