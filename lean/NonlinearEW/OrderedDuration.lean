import NonlinearEW.OrderedTime

/-!
# Bridge moments on arbitrary time intervals

An estimate for all durations starting from zero gives the same bound
on every subinterval. Normalization is undone only after integrating.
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
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (subrow bits Region)
attribute [local irreducible] heat finitize
variable {w : ℝ → ℝ≥0∞} {r R : ℝ} {x y : Fin 2 → ℝ}
  {n : ℕ} {p : Path (Fin 2 → ℝ)}
open Finset
open NonlinearEW.Positive (delta delta_inversion)
variable {H : Env (Fin 2 → ℝ) → ℝ} {u : ℝ≥0∞}
open NonlinearEW.Positive (badBound badRate bridgeConstant)
attribute [local irreducible] response D profileVersion
variable {ρ D₀ : ℝ}

lemma bridgeX_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L) (ht : 0 < t)
    (x y : Fin 2 → ℝ) :
    ∀ᵐ ω ∂P, ‖bridgeX α β b L t x y (N ω)‖ₑ =
      sol heat (weight β b L) 0 (kprof heat 0 y) (mass α β b L) (N ω) (t,x) / heat t x y := by
  have hd := band_heatData (g:=kprof heat 0 y) (isHarmonic_heat 0 y)
    (fun _ _ => heat_finite _ _ _) ha hβ hb hL
  have hm : Measurable (fun ω => sol heat (weight β b L) 0 (kprof heat 0 y)
      (mass α β b L) (N ω) (t,x)) :=
    (measurable_sol_kernel heat _ 0 _ measurable_heat hd.meas hd.harmonic.measurable _ N).comp
      ((measurable_const (a:=(t,x))).prodMk measurable_id)
  have he := lintegral_sol heat _ 0 _ hN isTransitionDensity_heat hd.meas hd.harmonic
    hd.nonneg hd.mass (t,x) ht.le
  filter_upwards [ae_finitize_eq hN,ae_lt_top hm (he.trans_ne (hd.finite (t,x) ht.le))]
    with ω hω hω'
  rw [Real.eNorm_eq_ofReal (bridgeX_nonneg _)]
  unfold bridgeX profileVersion
  rw [hω,← ENNReal.toReal_div,ENNReal.ofReal_toReal
    (ENNReal.div_ne_top hω'.ne (heat_ne_zero ht _ _))]

theorem bridgeX_translate (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L)
    (hr : 0 ≤ r) (y : Fin 2 → ℝ) (hq : s < q.1) :
    (∫⁻ ω, sol heat (weight β b L) s (kprof heat s y) (mass α β b L)
        (N ω) q ^ r ∂P) =
      (∫⁻ ω, ‖bridgeX α β b L (q.1-s) q.2 y (N ω)‖ₑ ^ r ∂P) * heat (q.1-s) q.2 y ^ r := by
  have ht := sub_pos.mpr hq
  have hf : Measurable (fun m => ‖bridgeX α β b L (q.1-s) q.2 y m‖ₑ ^ r) :=
    bridgeX_meas.eNorm.pow_const _
  have hM := clockShift_mecke (ν:=volume.prod (levyMeasure α)) hN s
  rw [← clockShift_law (ν:=volume.prod (levyMeasure α)) hN hf s,
    ← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hr (heat_finite _ _ _))]
  refine lintegral_congr_ae ?_
  filter_upwards [bridgeX_ae hM ha hβ hb hL ht q.2 y] with ω hω
  rw [hω,Kernel.map_apply _ (clockShift _ s).measurable,
    solK_clockShift heat _ s _ _ q y,← ENNReal.mul_rpow_of_nonneg _ _ hr,
    ENNReal.div_mul_cancel (heat_ne_zero ht _ _) (heat_finite _ _ _)]

theorem bridgeBound_iff (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hL : b ≤ L) (hr : 0 ≤ r) :
    BridgeBound N P (weight β b L) (mass α β b L) T r B ↔
      ∀ t, 0 < t → t ≤ T → ∀ x y,
        (∫⁻ ω, ‖bridgeX α β b L t x y (N ω)‖ₑ ^ r ∂P) ≤ B := by
  constructor
  · intro h t ht hT x y
    have he := h 0 y (t,x) ht (by simpa using hT)
    rw [bridgeX_translate hN ha hβ hb hL hr y (q:=(t,x)) ht,sub_zero] at he
    exact (ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (heat_ne_zero ht x y)) hr).ne'
      (ENNReal.rpow_ne_top_of_nonneg hr (heat_finite _ _ _))).mp he
  · intro h s y q hq hT
    rw [bridgeX_translate hN ha hβ hb hL hr y hq]
    exact mul_le_mul' (h _ (sub_pos.mpr hq) hT _ _) le_rfl

theorem PowerBand.stability (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hX : BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal D₀))
    (hs : PowerStep α κ (β*L) T r D₀) (hD : 4 * (bridgeVariance G ρ T + 2) ≤ D₀) :
    BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal (D₀ / 2)) :=
  (bridgeBound_iff hN h.alpha h.coupling.le h.lower h.interval
    (zero_le_one.trans hs.exponent.le)).mpr (fun _ => h.improve hN hX hs hD)

end NonlinearEW.Ordered
