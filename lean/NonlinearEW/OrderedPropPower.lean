import NonlinearEW.OrderedExpSpatial

/-!
# Subcritical moment bounds and exponential approximation

The small-parameter event is common to every probability space,
every allowed intensity, and all durations and spatial endpoints.
The auxiliary exponent is strictly between the target and two.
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

theorem PowerWindow.ratio_norm (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1 - s ≤ T) :
    eLpNorm (ratio N α β s y q) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((uniformMoment G ρ T) ^ (1/r)) := by
  have hr := zero_lt_one.trans h.exponent
  have hm : Measurable (ratio N α β s y q) := (kernel_meas_at _ _ _).div_const _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable,ENNReal.toReal_ofReal hr.le,
    ← ENNReal.ofReal_rpow_of_nonneg (uniformMoment_pos _ _ _).le (by positivity)]
  exact ENNReal.rpow_le_rpow (h.ratio_moment hN hk hG hβ he y hq hT) (by positivity)

structure PowerConclusion (α β κ G ρ T v : ℝ) : Prop where
  norm : PowerWindow α G ρ T v
  higher : v < startOrder v
  decay : 0 < exponentCost (ρ/2) v (startOrder v)
  approximation : ∀ t, 0 < t → t ≤ T →
    ExpData α β (physicalCap α β ρ) t T κ G ρ (startOrder v)

theorem proposition_power (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hp : 1 < v) (hp' : v < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 → PowerConclusion α β κ G ρ T v := by
  have h₁ : v < startOrder v := by unfold startOrder; linarith
  have h₂ : startOrder v < 2 := by unfold startOrder; linarith
  filter_upwards [power_window_eventually hG hρ hT hm hp hp',
    exp_data_eventually hG hρ hT hm (hp.trans h₁) h₂] with τ h h'
  intro α β κ hτ hk hk' hβ he
  rw [← hτ,sub_sub_cancel] at h
  exact ⟨h,h₁,exponentCost_pos (half_pos hρ) hp h₁,
    fun t => h' α β κ t hτ hk hk' hβ he⟩

theorem bridge_prop (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hp : 1 < v) (hp' : v < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
        (hN : SatisfiesMecke N P (intensity 2 α)),
      ∀ t, 0 < t → t ≤ T → ∀ x y,
        eLpNorm (ratio N α β 0 y (t,x)) (ENNReal.ofReal v) P ≤
          ENNReal.ofReal ((uniformMoment G ρ T) ^ (1/v)) ∧
        ∃ h : AdmissibleData α β (physicalCap α β ρ) t T κ G,
          eLpNorm (ratio N α β 0 y (t,x) - h.bridge hN x y) (ENNReal.ofReal v) P ≤
            expBound G ρ T α v (startOrder v) 1 (bridgeVariance G ρ T) := by
  filter_upwards [proposition_power hG hρ hT hm hp hp'] with τ h
  intro α β κ hτ hk hk' hβ he Ω _ P _ N _ hN t ht ht' x y
  have hu := h α β κ hτ hk hk' hβ he
  have hd := hu.approximation t ht ht'
  rw [← hτ] at he
  exact ⟨hu.norm.ratio_norm hN hk hk' hβ he y ht (by simpa using ht'),
    hd.toAdmissibleData,hd.bridge_exp hN hp hu.higher x y⟩

/-- Bridge part of Proposition 4.3. Choose C, c and a common neighbourhood of
zero before choosing the intensity. At each duration the same admissible
approximation works for all Poisson realizations and both endpoints. -/
theorem uniform_bridge_estimate {G ρ T p : ℝ} (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hp : 1 < p) (hp' : p < 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
        α*β^α = κ*τ^2 →
        ∀ t : ℝ, 0 < t → t ≤ T →
        ∃ A : AdmissibleData α β (physicalCap α β ρ) t T κ G,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
          (hN : SatisfiesMecke N P (intensity 2 α)), ∀ x y : Fin 2 → ℝ,
          eLpNorm (ratio N α β 0 y (t,x)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
          eLpNorm (ratio N α β 0 y (t,x) - A.bridge hN x y) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (C * Real.exp (-c/τ)) := by
  let C₁ := uniformMoment G ρ T ^ (1/p)
  let C₂ := powerSize G ρ T p (startOrder p) 1 (bridgeVariance G ρ T)
  let C := max 1 (max C₁ C₂)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₁ : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr : p < startOrder p := by unfold startOrder; linarith
  refine ⟨C, exponentCost (ρ/2) p (startOrder p), hC, exponentCost_pos (half_pos hρ) hp hr, ?_⟩
  filter_upwards [proposition_power hG hρ hT hm hp hp'] with τ h
  intro α β κ hτ hk hk' hβ he t ht ht'
  have u := h α β κ hτ hk hk' hβ he
  have d := u.approximation t ht ht'
  refine ⟨d.toAdmissibleData, ?_⟩
  intro Ω _ P _ N _ hN x y
  rw [← hτ] at he
  constructor
  · exact (u.norm.ratio_norm hN hk hk' hβ he y (q := (t,x)) ht
      (by simpa using ht')).trans (ENNReal.ofReal_le_ofReal h₁)
  · apply (d.bridge_exp hN hp hr x y).trans
    unfold expBound expError
    rw [hτ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)

end NonlinearEW.Ordered
