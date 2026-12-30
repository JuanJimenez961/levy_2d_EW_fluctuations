import NonlinearEW.OrderedRestore

/-!
# Uniform bridge estimates with all large marks restored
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

def physicalCap (α β ρ : ℝ) := Real.exp (ρ/(2-α)) / β

lemma physicalCap_pos (hβ : 0 < β) (α ρ : ℝ) : 0 < physicalCap α β ρ :=
  div_pos (Real.exp_pos _) hβ

lemma physicalCap_eq (hβ : 0 < β) (α ρ : ℝ) :
    β * physicalCap α β ρ = Real.exp (ρ/(2-α)) :=
  mul_div_cancel₀ _ hβ.ne'

structure PowerWindow (α G ρ T r : ℝ) : Prop extends PowerRange α G ρ T r where
  exponent : 1 < r
  below : r < α
  size : 0 < G
  cap : 0 < ρ
  horizon : 0 < T
  tail : G * (2-α)^2 / (α-r) * (2 * bridgeThreshold G ρ T) * bridgeCost T r ≤ 1

theorem power_window_eventually (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hr : 1 < r) (hr' : r < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, PowerWindow (2-τ) G ρ T r := by
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun τ : ℝ => G * τ^2 / (2-τ-r) *
      (2 * bridgeThreshold G ρ T) * bridgeCost T r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((hi.pow 2).const_mul G).div ((hi.const_sub 2).sub_const r)
      (by linarith : (2:ℝ)-0-r ≠ 0)).mul_const
        (2 * bridgeThreshold G ρ T)).mul_const (bridgeCost T r)
  filter_upwards [power_range_eventually hρ hT hm hr hr',Ioo_mem_nhdsGT (sub_pos.mpr hr'),
    h.eventually (ge_mem_nhds zero_lt_one)] with τ hu hτ he
  exact ⟨hu,hr,by linarith [hτ.2],hG,hρ,hT,by rwa [sub_sub_cancel]⟩

def uniformMoment (G ρ T : ℝ) := 2 * bridgeThreshold G ρ T

lemma uniformMoment_pos (G ρ T : ℝ) : 0 < uniformMoment G ρ T :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (bridgeThreshold_one _ _ _))

namespace PowerWindow

lemma tail_small (h : PowerWindow α G ρ T r)
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2) :
    ENNReal.ofReal (tailMoment α β (physicalCap α β ρ) r) *
      (2 * ENNReal.ofReal (bridgeThreshold G ρ T)) * ENNReal.ofReal (bridgeCost T r) ≤ 1 := by
  have hd := zero_lt_one.trans_le (bridgeThreshold_one G ρ T)
  have hr := h.below
  have hp : 0 < α := by linarith [h.alpha]
  have h₀ := tailMoment_nonneg hp.le hβ.le (physicalCap_pos hβ α ρ) hr
  have hw := bridgeCost_pos T (hr.trans h.upper)
  have hM : 1 ≤ Real.exp (ρ/(2-α)) :=
    Real.one_le_exp (div_pos h.cap (sub_pos.mpr h.upper)).le
  have h₁ : tailMoment α β (physicalCap α β ρ) r ≤ G * (2-α)^2 / (α-r) := by
    rw [tailMoment_scale hβ (physicalCap_pos hβ α ρ) he,physicalCap_eq hβ]
    refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hr.le)
    have hw' : Real.exp (ρ/(2-α)) ^ (r-α) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hM (sub_nonpos.mpr hr.le)
    exact (mul_le_of_le_one_right (by positivity) hw').trans
      (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) hw.le).trans h.tail)

theorem upper_bound (h : PowerWindow α G ρ T r) (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (hb : 0 < b) (hL : b ≤ physicalCap α β ρ) :
    BridgeBound N P (weightTop β b) (massTop α β b) T r
      (ENNReal.ofReal (uniformMoment G ρ T)) := by
  have hu := h.band hN hk hG hβ hb hL he (physicalCap_eq hβ _ _)
  rw [uniformMoment,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact hu.restore hN h.alpha h.upper hβ.le hb hL h.exponent h.below
    ENNReal.ofReal_ne_top (h.tail_small hk hG hβ he)

end PowerWindow
end NonlinearEW.Ordered
