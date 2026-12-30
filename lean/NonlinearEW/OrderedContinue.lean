import NonlinearEW.OrderedIncrement

/-!
# Continuation from a smaller coupling

The step size is common to all durations and endpoints. A finite
iteration therefore propagates the improved estimate to the entire
parameter interval.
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
variable {γ : ℝ}

theorem continue_bridge (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 0 < a) (he : a ≤ β) (hα : 1 < α) (hα' : α < 2) (hb : 0 < b) (hL : b ≤ L)
    (ht : 0 < T) (hr : 1 < r) (hr' : r < α)
    (hD : 0 < D₀) (hv : 4 * (bridgeVariance G ρ T + 2) ≤ D₀)
    (h₀ : BridgeBound N P (weight a b L) (mass α a b L) T r (ENNReal.ofReal D₀))
    (hs : ∀ γ ∈ Set.Icc a β, ∃ κ', PowerBand α γ b L T κ' G ρ ∧ PowerStep α κ' (γ*L) T r D₀) :
    BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal D₀) := by
  let v := (α+2)/2
  have h₁ : α < v := by unfold v; linarith
  have h₂ : v < 2 := by unfold v; linarith
  have h₃ : 0 < v := by linarith
  have hr₀ := zero_le_one.trans hr.le
  let M := 2 * Real.exp (bandMomentRate α β v L * T)
  obtain ⟨δ,hδ,hstep⟩ := uniform_transfer (P:=P) hD
    (incrementCost_nonneg hα hb hL ht.le) (by unfold M; positivity : 0 ≤ M)
    hr (hr'.trans h₁) (hr'.trans hα').le
  refine finite_continuation he hδ
    (fun γ => BridgeBound N P (weight γ b L) (mass α γ b L) T r (ENNReal.ofReal D₀))
    h₀ ?_
  intro γ hγ γ' hγ' hδ' hγX
  obtain ⟨κ',h,hs'⟩ := hs γ hγ
  have hγ₀ := ha.trans_le hγ.1
  have hγ₁ := hγ₀.trans_le hγ'.1
  have hX := (bridgeBound_iff hN hα hγ₀.le hb hL hr₀).mp (h.stability hN hγX hs' hv)
  have hY := (bridgeBound_iff hN hα hγ₁.le hb hL h₃.le).mp
    (bridgeBound_high hN hα hγ₁.le hγ'.2 hb hL h₁ h₂ (T:=T))
  refine (bridgeBound_iff hN hα hγ₁.le hb hL hr₀).mpr fun t ht' hT x y =>
    hstep _ _ (fun _ => bridgeX_nonneg _) (fun _ => bridgeX_nonneg _)
      (bridgeX_meas.comp N.measurable) (bridgeX_meas.comp N.measurable)
      (hX t ht' hT x y) (hY t ht' hT x y)
      (bridgeX_increment hN hα hb hL hγ₀.le hγ'.1 hδ' ht' hT x y)

namespace PowerBand

lemma lower_strength (h : PowerBand α β b L T κ G ρ)
    (hγ : 0 < γ) (he : γ ≤ β) (hm : 1 ≤ γ*L) :
    PowerBand α γ b L T (κ*(γ/β)^α) G ρ := by
  have hc := h.coupling
  have ht := h.region.lambda
  have h₀ : 0 ≤ α := by linarith [h.alpha]
  have hr : Region (κ*(γ/β)^α) (γ*L) (2-α) T G ρ := by
    refine { h.region with
      lambda := by positivity
      bound := (mul_le_of_le_one_right ht.le (Real.rpow_le_one (by positivity)
        ((div_le_one hc).mpr he) h₀)).trans h.region.bound
      cap := hm
      exponential := (mul_le_mul_of_nonneg_right he (h.lower.le.trans h.interval)).trans
        h.region.exponential }
  refine ⟨hr,hγ,h.lower,h.interval,?_⟩
  rw [mul_right_comm κ,← h.scale,mul_assoc,← Real.mul_rpow hc.le (by positivity),
    mul_div_cancel₀ _ hc.ne']

lemma lower_step (h : PowerBand α β b L T κ G ρ)
    (hs : PowerStep α κ (β*L) T r D₀) (hγ : 0 < γ) (he : γ ≤ β) :
    PowerStep α (κ*(γ/β)^α) (γ*L) T r D₀ := by
  have hc := h.coupling
  have hd := zero_lt_one.trans_le hs.threshold
  have hL := h.lower.trans_le h.interval
  have h₀ := zero_lt_one.trans hs.exponent
  have hk := h.region.lambda
  have hC := NonlinearEW.Positive.badConstant_pos
    (show r-1 < 1 by linarith [hs.below,h.upper]) h.region.horizon
  have hm : γ*L = (γ/β)*(β*L) := by field_simp
  refine { hs with rate := le_trans ?_ hs.rate }
  have hγ₀ := div_pos hγ hc
  have hp : (γ/β)^r ≤ 1 := Real.rpow_le_one hγ₀.le ((div_le_one hc).mpr he) h₀.le
  rw [badRate,badRate,hm,Real.mul_rpow hγ₀.le (mul_pos hc hL).le]
  have hpow : (γ/β)^α * (γ/β)^(1+(r-1)-α) = (γ/β)^r := by
    rw [← Real.rpow_add hγ₀]
    ring_nf
  calc
    _ = (8*D₀ * badConstant (r-1) T * κ * (β*L)^(1+(r-1)-α)) *
        ((γ/β)^α * (γ/β)^(1+(r-1)-α)) := by ring
    _ ≤ _ := by rw [hpow]; exact mul_le_of_le_one_right (by positivity) hp

theorem continuation (h : PowerBand α β b L T κ G ρ)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hs : PowerStep α κ (β*L) T r D₀)
    (hv : 4 * (bridgeVariance G ρ T + 2) ≤ D₀)
    (h₀ : BridgeBound N P (weight L⁻¹ b L) (mass α L⁻¹ b L) T r (ENNReal.ofReal D₀)) :
    BridgeBound N P (weight β b L) (mass α β b L) T r (ENNReal.ofReal D₀) := by
  have hL := h.lower.trans_le h.interval
  have he : L⁻¹ ≤ β := (inv_le_iff_one_le_mul₀ hL).mpr h.region.cap
  refine continue_bridge hN (inv_pos.mpr hL) he h.alpha h.upper h.lower h.interval
    h.region.horizon hs.exponent hs.below (zero_lt_one.trans_le hs.threshold) hv h₀ ?_
  intro γ hγ
  have hp := (inv_pos.mpr hL).trans_le hγ.1
  exact ⟨_,h.lower_strength hp hγ.2 ((inv_le_iff_one_le_mul₀ hL).mp hγ.1),
    h.lower_step hs hp hγ.2⟩

end PowerBand
end NonlinearEW.Ordered
