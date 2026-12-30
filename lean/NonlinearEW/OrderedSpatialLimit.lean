import NonlinearEW.OrderedTestLimit

/-!
# The signed spatial comparison at infinite activity

The positive-cutoff spatial chaos is tested on the same Poisson
configuration as the positive solution. Passing to the two limits
preserves the estimate including the extra small factor for free ends.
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

theorem RangeData.spatial_upper (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hg : IsHarmonic heat volume 0 g)
    (hf : ∀ q, 0 ≤ q.1 → g q ≠ ∞)
    (hφ : Measurable φ) (htest : testMass g t φ ≠ ∞)
    (e : Ends) (k : ℕ) (hk : invLevel k ≤ L) :
    (∫⁻ ω, ‖maskedSpatial α (weight β (invLevel k) L) 0 g
      (atomChi e (2-α) (β*L) t β) t φ (N ω) - testStep N α β t g φ k ω‖ₑ ∂P) ≤
      testMass g t φ * ENNReal.ofReal (approximationRate e α κ (β*L) T) := by
  let χ := atomChi (X:=Fin 2 → ℝ) e (2-α) (β*L) t β
  let U := fun x ω => masked α (weight β (invLevel k) L) 0 g χ (t,x) (N ω)
  let V := fun x => upperStep N α β 0 g (t,x) k
  have hχ : Mask χ := atomChi_mask _ _ _ _ _
  have hu : Measurable (uncurry U) :=
    (measurable_masked (measurable_weight β (invLevel k) L) hg.measurable 0 α hχ).comp
      (((measurable_const (a:=t)).prodMk measurable_fst).prodMk (N.measurable.comp measurable_snd))
  have hv : Measurable (uncurry V) := upperStep_spatial_meas hg.measurable k
  have h₁ (x) : (∫⁻ ω, ‖V x ω‖ₑ ∂P) ≤ g (t,x) :=
    upperStep_first hN hg h.alpha h.coupling.le (q:=(t,x)) h.pos.le k
  have h₂ := band_heatData hg hf h.alpha h.coupling.le (invLevel_pos k) hk
  refine le_trans (lintegral_mono_ae ?_) (tested_pair_bound hu hv hφ htest
    ENNReal.ofReal_ne_top h₁ (h.masked_upper hN hg hf (invLevel_pos k) hk e))
  filter_upwards [h₂.maskedSpatial_fubini hN hχ h.pos.le hφ htest] with ω he
  rw [he]
  exact le_rfl

theorem RangeData.spatial_bound (h : RangeData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (m : Profile)
    (hφ : Measurable φ) (htest : testMass m.val t φ ≠ ∞) (e : Ends)
    (h₂ : SecondSeries (intensity 2 α) t
      (maskedSpatialKernel (weight β 0 L) 0 m.val (atomChi e (2-α) (β*L) t β) t φ)) :
    (∫⁻ ω, ‖h₂.value hN ω - testFull N α β t m.val φ ω‖ₑ ∂P) ≤
      testMass m.val t φ * ENNReal.ofReal (approximationRate e α κ (β*L) T) := by
  let χ := atomChi (X:=Fin 2 → ℝ) e (2-α) (β*L) t β
  let Y := fun k ω => maskedSpatial α (weight β (invLevel k) L) 0 m.val χ t φ (N ω)
  let X := testStep N α β t m.val φ
  have hχ : Mask χ := atomChi_mask _ _ _ _ _
  have my (k) : Measurable (Y k) := by
    unfold Y
    rw [maskedSpatial]
    exact (measurable_chaos (measurable_maskedSpatialKernel
      (measurable_weight β (invLevel k) L) m.heatFlow.measurable 0 hχ t hφ)).comp N.measurable
  have mx (k) : Measurable (X k) :=
    test_meas hφ (upperStep_spatial_meas (N:=N) (α:=α) (β:=β) (t:=t) m.heatFlow.measurable k)
  have hy : TendstoInMeasure P Y atTop (h₂.value hN) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      ((maskedSpatial_limit hN m.heatFlow m.finite h.alpha h.coupling.le h.cutoff hχ
        h.pos.le hφ htest h₂).comp inverse_tendsto)
  have hx : TendstoInMeasure P X atTop (testFull N α β t m.val φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (testStep_limit hN m h.alpha h.upper h.coupling.le h.pos.le hφ htest)
  refine integral_bound_in_measure my mx hy hx ?_
  filter_upwards [tendsto_invLevel.eventually_lt_const h.cutoff] with k hk
  exact h.spatial_upper hN m.heatFlow m.finite hφ htest e k hk.le

theorem spatial_mean (hN : SatisfiesMecke N P (intensity 2 α)) (e : Ends)
    (h₂ : SecondSeries (intensity 2 α) t
      (maskedSpatialKernel (weight β 0 L) 0 g (atomChi e (2-α) (β*L) t β) t φ)) :
    (∫ ω, h₂.value hN ω ∂P) = ∫ x, φ x * (g (t,x)).toReal := by
  rw [h₂.mean,maskedSpatialKernel,atomChi_zero,one_mul]
  simp only [spatialKernel,heatKernel,heatProduct]

end NonlinearEW.Ordered
