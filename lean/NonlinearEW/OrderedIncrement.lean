import NonlinearEW.OrderedTransfer

/-!
# A common modulus in the strength of a fixed band

The first moment follows from monotonicity of the positive expansion
and the change in its compensator. A larger moment bounds the tails
uniformly over the same range of strengths.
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
variable {δ β' v : ℝ}

def incrementCost (α b L T : ℝ) := 2 * mass α 1 b L * T

lemma incrementCost_nonneg (ha : 1 < α) (hb : 0 < b) (hL : b ≤ L) (hT : 0 ≤ T) :
    0 ≤ incrementCost α b L T :=
  mul_nonneg (mul_nonneg (by norm_num) (mass_nonneg ha zero_le_one hb hL)) hT

theorem bridgeX_increment (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hb : 0 < b) (hL : b ≤ L) (hβ : 0 ≤ β) (he : β ≤ β') (hd : β'-β ≤ δ)
    (ht : 0 < t) (hT : t ≤ T) (x y : Fin 2 → ℝ) :
    (∫⁻ ω, ‖bridgeX α β' b L t x y (N ω) - bridgeX α β b L t x y (N ω)‖ₑ ∂P) ≤
      ENNReal.ofReal (incrementCost α b L T * δ) := by
  have hw : weight β b L ≤ weight β' b L := by
    intro z
    simp only [weight,indicator]
    split
    next hz => exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (hb.trans hz.1).le)
    exact le_rfl
  have hm : mass α β' b L - mass α β b L = mass α 1 b L * (β'-β) := by
    unfold mass
    ring
  have hm' := mass_nonneg ha zero_le_one hb hL
  have hc : mass α β b L ≤ mass α β' b L := sub_nonneg.mp
    (hm ▸ mul_nonneg hm' (sub_nonneg.mpr he))
  have h := lintegral_sol_sub_le heat 0 (kprof heat 0 y) hN isTransitionDensity_heat
    (measurable_weight β b L) (measurable_weight β' b L) hw (isHarmonic_heat 0 y)
    (mass_nonneg ha hβ hb hL) hc (lintegral_weight ha hβ hb hL)
    (lintegral_weight ha (hβ.trans he) hb hL) (t,x) ht.le (heat_finite _ _ _)
  simp only [hm,kprof,sub_zero] at h
  unfold bridgeX
  refine normalized_error (heat_ne_zero ht x y) (heat_finite t x y)
    (le_trans (lintegral_mono_ae ?_) (h.trans ?_))
  · filter_upwards [ae_finitize_eq hN] with ω hω
    unfold profileVersion
    rw [hω]
    exact enorm_toReal_sub_toReal_le _ _
  · rw [mul_comm _ (heat t x y),← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hl := mul_le_mul (mul_le_mul_of_nonneg_left hd hm') hT ht.le
      (mul_nonneg hm' ((sub_nonneg.mpr he).trans hd))
    unfold incrementCost
    linarith [Real.add_one_le_exp (-(mass α 1 b L * (β'-β) * t))]

lemma bandMomentRate_bound (ha : 1 < α) (hβ : 0 ≤ β) (he : β ≤ β') (hL : 0 < L)
    (hv : α < v) (hv' : v < 2) :
    0 < bandMomentRate α β v L ∧ bandMomentRate α β v L ≤ bandMomentRate α β' v L := by
  have ha' : 0 < α := by linarith
  have hv₀ := ha'.trans hv
  have hδ := sub_pos.mpr hv
  have hd : ((2:ℕ):ℝ)*(v-1)/2 < 1 := by norm_num; linarith
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr hd)
  have hK := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hβ he hv₀.le) ha'.le)
      (Real.rpow_nonneg hL.le (v-α))) hδ.le
  refine ⟨momentRate_pos (by positivity) hd,?_⟩
  unfold bandMomentRate momentRate
  exact Real.rpow_le_rpow (by positivity) (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hK (by norm_num)) (by norm_num)) hg.le) _)
    (div_nonneg zero_le_one (sub_nonneg.mpr hd.le))

theorem bridgeBound_high (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (hβ : 0 ≤ β) (he : β ≤ β') (hb : 0 < b) (hL : b ≤ L)
    (hv : α < v) (hv' : v < 2) :
    BridgeBound N P (weight β b L) (mass α β b L) T v
      (ENNReal.ofReal (2 * Real.exp (bandMomentRate α β' v L * T))) := by
  intro s y q hq hT
  have hh := bandMomentRate_bound ha hβ he (hb.trans_le hL) hv hv'
  refine (bridge_band_moment hN ha hβ hb hL hv hv' y hq.le).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by norm_num))) le_rfl)
  exact mul_le_mul hh.2 hT (sub_nonneg.mpr hq.le) (hh.1.le.trans hh.2)

end NonlinearEW.Ordered
