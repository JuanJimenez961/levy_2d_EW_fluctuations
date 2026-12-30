import NonlinearEW.OrderedExpBound

/-!
# The exponential cap and admissible approximations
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
open NonlinearEW.Positive (critical)
variable {τ : ℝ}
open NonlinearEW.Positive (pointConstant spatialConstant pointConstant_pos spatialConstant_pos
  bridgeConstant_pos minimumCap_one fixed_cap_eventually)
variable {v H : ℝ}

def firstConstant (G T : ℝ) := (16 * badConstant 0 T + 4*(1+T)) * G * (1+T)

lemma firstConstant_pos (hG : 0 < G) (hT : 0 < T) : 0 < firstConstant G T := by
  have hc := NonlinearEW.Positive.badConstant_pos zero_lt_one hT
  unfold firstConstant
  positivity

structure ExpData (α β L t T κ G ρ r : ℝ) : Prop extends AdmissibleData α β L t T κ G where
  power : PowerWindow α G ρ T r
  choice : β * L = Real.exp (ρ/(2-α))

theorem exp_data_eventually (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hr : 1 < r) (hr' : r < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ t : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 → 0 < t → t ≤ T →
        ExpData α β (physicalCap α β ρ) t T κ G ρ r := by
  filter_upwards [power_window_eventually hG hρ hT hm hr hr',
    fixed_cap_eventually hρ (minimumCap T G)] with τ h hl
  intro α β κ t hτ hk hk' hβ he ht ht'
  rw [← hτ,sub_sub_cancel] at h
  rw [← hτ] at he hl
  refine ⟨admissible_of_region (ρ:=ρ) ?_ hβ ?_ ht ht' he,h,physicalCap_eq hβ α ρ⟩
  · rw [physicalCap_eq hβ]
    exact h.region _ hk hk'
  · rwa [physicalCap_eq hβ]

namespace ExpData

lemma region (h : ExpData α β L t T κ G ρ r) : Region κ (β*L) (2-α) T G ρ := by
  rw [h.choice]
  exact h.power.region _ h.lambda h.bound

lemma first_rate (h : ExpData α β L t T κ G ρ r) (e : Ends) :
    approximationRate e α κ (β*L) T ≤
      firstConstant G T * Real.exp (-(ρ/2)/(2-α)) := by
  have hT := h.power.horizon
  have hρ := h.power.cap
  have ht := h.region.pos
  have ht' := h.region.small
  have hG := h.power.size
  have hc := NonlinearEW.Positive.badConstant_pos zero_lt_one hT
  have hk := h.lambda
  have hm : (β*L)^(1-α) ≤ Real.exp (-(ρ/2)/(2-α)) := by
    refine (Real.rpow_le_rpow_of_exponent_le h.region.cap
      (show 1-α ≤ -(1/2) by linarith [h.lower])).trans_eq ?_
    rw [h.choice,← Real.exp_mul]
    congr 1
    ring
  have hf : signedFactor e (2-α) T ≤ 1+T := by
    unfold signedFactor
    split
    · have he : (2-α)^2 ≤ 1 := by nlinarith
      exact (mul_le_of_le_one_right hT.le he).trans (by linarith)
    · linarith
  rw [firstConstant,mul_right_comm _ (1+T)]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left h.bound (by positivity)) hm
      (Real.rpow_nonneg h.size.le _) (by positivity)) hf (h.factor_pos e).le (by positivity)

lemma first_exp (h : ExpData α β L t T κ G ρ r) (e : Ends) (hv : 0 ≤ v)
    (hB : B ≤ ENNReal.ofReal v) :
    B * ENNReal.ofReal (approximationRate e α κ (β*L) T) ≤
      ENNReal.ofReal ((v * firstConstant G T) * Real.exp (-(ρ/2)/(2-α))) := by
  rw [mul_assoc,ENNReal.ofReal_mul hv]
  exact mul_le_mul' hB (ENNReal.ofReal_le_ofReal (h.first_rate e))

end ExpData
end NonlinearEW.Ordered
