import NonlinearEW.OrderedPowerBand

/-!
# Geometric summation of the fractional-power comparison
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
variable {M : ℝ}

structure PowerStep (α κ M T r D₀ : ℝ) : Prop where
  exponent : 1 < r
  below : r < α
  threshold : 1 ≤ D₀
  margin : (2-α)/(α-r) ≤ 1/8
  rate : badRate (8*D₀) α κ M T (r-1) ≤ 1/2

theorem PowerStep.geometric (h : PowerStep α κ M T r D₀)
    (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (hT : 0 < T) :
    (∑' k : ℕ, (8 * ENNReal.ofReal D₀) ^ (k+1) *
      ENNReal.ofReal (badBound .bridge (k+1) α κ M T (r-1))) ≤ ENNReal.ofReal (1/8) := by
  have hd : 0 < D₀ := zero_lt_one.trans_le h.threshold
  have hq : 1+(r-1) < α := by linarith [h.below]
  have hs := NonlinearEW.Positive.weighted_bad_tsum_le hq ha (by positivity : 0 ≤ 8*D₀)
    hk hM hT h.rate .bridge
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    show NonlinearEW.Positive.badFactor .bridge (2-α) T = 1 by rfl,
    one_mul,show α-1-(r-1)=α-r by ring] at hs
  refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_of_le_one_right
    (div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h.below.le))
    (by linarith [h.rate] : 2 * badRate (8*D₀) α κ M T (r-1) ≤ 1)).trans h.margin

theorem PowerBand.comparison (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hX : BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal D₀))
    (hs : PowerStep α κ (β*L) T r D₀) (hR : 0 ≤ R)
    (ht : 0 < t) (hT : t ≤ T) (x y : Fin 2 → ℝ) :
    |∫ ω, (bridgeY α β b L t x y (N ω) - bridgeX α β b L t x y (N ω)) *
        bridgeF α β b L t x y r R (N ω) ∂P| ≤ D₀ / 8 := by
  have hb : 1 ≤ ENNReal.ofReal D₀ :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hs.threshold
  have hD : 0 ≤ D₀ := zero_le_one.trans hs.threshold
  let F := bridgeF α β b L t x y r R
  let χ := atomChi .bridge (2-α) (β*L) t β (X:=Fin 2 → ℝ)
  let Y := masked α (weight β b L) 0 (kprof heat 0 y) χ (t,x)
  let X := profileVersion α (weight β b L) 0 (kprof heat 0 y) (mass α β b L) (t,x)
  have he : ‖∫ ω, (Y (N ω) - X (N ω)) * F (N ω) ∂P‖ₑ ≤
      heat t x y * ENNReal.ofReal D₀ * ENNReal.ofReal (1/8) := by
    unfold Y X F χ
    rw [(h.data y).masked_difference hN bridgeF_meas (bridgeF_bound hR)
      (atomChi_mask _ _ _ _ _) (atomChi_zero _ _ _ _ _ _) (t,x) ht.le]
    refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ (mul_le_mul' le_rfl
      (hs.geometric h.upper h.region.lambda.le h.region.cap_pos h.region.horizon)))
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k => h.mixed_power hN hX hb hs.exponent hs.below hR ht hT x y
      (Nat.succ_pos k)
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_toReal (heat_finite t x y),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hD)] at he
  have hpos := heat_real_pos ht x y
  have he' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  change |∫ ω, (Y (N ω) / (heat t x y).toReal - X (N ω) / (heat t x y).toReal) *
    F (N ω) ∂P| ≤ D₀ / 8
  simp_rw [← sub_div,div_mul_eq_mul_div]
  rw [integral_div,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  exact he'.trans_eq (by ring)

end NonlinearEW.Ordered
