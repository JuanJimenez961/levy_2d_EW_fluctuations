import NonlinearEW.OrderedContinue

/-!
# The starting point for continuation

At strength one over the physical upper cutoff the rescaled cap is
one. Its intensity carries the small factor from the original cap.
This controls a moment of order strictly above the stability index.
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

def startOrder (α : ℝ) := (α+2)/2

def startBound (T : ℝ) := 1 + 2 * Real.exp (Real.exp 1 * T)

theorem startBound_one (T : ℝ) : 1 ≤ startBound T :=
  le_add_of_nonneg_right (by positivity)

namespace PowerBand

lemma start_scale (h : PowerBand α β b L T κ G ρ) :
    α * L⁻¹ ^ (startOrder α) * L ^ (startOrder α - α) / (startOrder α - α) =
      2 * κ * (2-α) / (β*L)^α := by
  have hL := h.lower.trans_le h.interval
  have hh := h.coupling
  have ht := sub_pos.mpr h.upper
  have he : startOrder α - α = (2-α)/2 := by unfold startOrder; ring
  rw [Real.inv_rpow hL.le,Real.rpow_sub hL,Real.mul_rpow hh.le hL.le,he]
  have h₁ := Real.rpow_pos_of_pos hL (startOrder α)
  have h₂ := Real.rpow_pos_of_pos hL α
  have h₃ := Real.rpow_pos_of_pos hh α
  field_simp
  nlinarith [h.scale]

lemma start_gamma (h : PowerBand α β b L T κ G ρ)
    (hM : 128 * G ≤ (2-α) * (β*L)) (hg : Real.Gamma ((2-α)/2 + 1) ≤ 2) :
    8 * (2 * κ * (2-α) / (β*L)^α) * Real.Gamma ((2-α)/2) ≤ (2-α)/2 := by
  have ht := sub_pos.mpr h.upper
  have hk := h.region.lambda
  have hm := h.region.cap_pos
  have he : β*L ≤ (β*L)^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h.region.cap h.alpha.le
  have hp := Real.rpow_pos_of_pos hm α
  have hγ : 0 < (2-α)/2 := by positivity
  calc
    _ = 32 * κ * Real.Gamma ((2-α)/2+1) / (β*L)^α := by
      rw [Real.Gamma_add_one hγ.ne']
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left hg hk.le, h.region.bound,
        mul_le_mul_of_nonneg_left he ht.le]

lemma start_rate (h : PowerBand α β b L T κ G ρ)
    (hM : 128 * G ≤ (2-α) * (β*L)) (hg : Real.Gamma ((2-α)/2 + 1) ≤ 2) :
    bandMomentRate α L⁻¹ (startOrder α) L ≤ Real.exp 1 := by
  have ht := sub_pos.mpr h.upper
  have hk := h.region.lambda
  have hm := h.region.cap_pos
  have he : 1 - ((2:ℕ):ℝ)*(startOrder α-1)/2 = (2-α)/2 := by
    unfold startOrder
    norm_num
    ring
  have hd : 0 < (2-α)/2 := by positivity
  have hγ := Real.Gamma_pos_of_pos hd
  rw [bandMomentRate,momentRate,he,h.start_scale,← mul_assoc (2:ℝ),show (2:ℝ)*4=8 by norm_num]
  refine (Real.rpow_le_rpow (by positivity)
    ((add_le_add_left (h.start_gamma hM hg) 1).trans (Real.add_one_le_exp _))
    (by positivity : 0 ≤ 1 / ((2-α)/2))).trans_eq ?_
  rw [← Real.exp_mul,mul_one_div_cancel hd.ne']

lemma start_high (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hM : 128 * G ≤ (2-α) * (β*L)) (hg : Real.Gamma ((2-α)/2 + 1) ≤ 2) :
    BridgeBound N P (weight L⁻¹ b L) (mass α L⁻¹ b L) T (startOrder α)
      (ENNReal.ofReal (2 * Real.exp (Real.exp 1 * T))) := by
  have hL := h.lower.trans_le h.interval
  have h₁ : α < startOrder α := by unfold startOrder; linarith [h.upper]
  have h₂ : startOrder α < 2 := by unfold startOrder; linarith [h.upper]
  have hh := bridgeBound_high (T:=T) hN h.alpha (inv_pos.mpr hL).le le_rfl h.lower
    h.interval h₁ h₂
  intro s y q hq hT
  exact (hh s y q hq hT).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (h.start_rate hM hg) h.region.horizon.le))
      (by norm_num))) le_rfl)

lemma start (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hM : 128 * G ≤ (2-α) * (β*L)) (hg : Real.Gamma ((2-α)/2 + 1) ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ α) (hD : startBound T ≤ D₀) :
    BridgeBound N P (weight L⁻¹ b L) (mass α L⁻¹ b L) T r (ENNReal.ofReal D₀) := by
  have hL := h.lower.trans_le h.interval
  have hv : r ≤ startOrder α := by unfold startOrder; linarith [h.upper]
  have he := (bridgeBound_iff hN h.alpha (inv_pos.mpr hL).le h.lower h.interval
    (hr.trans hv)).mp (h.start_high hN hM hg)
  refine (bridgeBound_iff hN h.alpha (inv_pos.mpr hL).le h.lower h.interval hr).mpr ?_
  intro t ht hT x y
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hD)
  rw [startBound,ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  refine le_trans ?_ (add_le_add le_rfl (he t ht hT x y))
  have h₁ : (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂P) = 1 := by simp
  rw [← h₁,← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω => ?_
  rcases le_total ‖bridgeX α L⁻¹ b L t x y (N ω)‖ₑ 1 with hw|hw
  · exact (ENNReal.rpow_le_one hw hr).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hw hv).trans le_add_self

end PowerBand
end NonlinearEW.Ordered
