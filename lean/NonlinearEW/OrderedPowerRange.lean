import NonlinearEW.OrderedInitialRate

/-!
# Parameters for the finite-band uniform bridge estimate

All conditions are simultaneous for every strength in the allowed
range, every positive lower cutoff, and every duration up to the
fixed horizon.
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
open NonlinearEW.Positive (critical fixed_cap_eventually region_eventually)
variable {τ M : ℝ}

def bridgeThreshold (G ρ T : ℝ) :=
  max (startBound T) (4 * (bridgeVariance G ρ T + 2))

lemma bridgeThreshold_one (G ρ T : ℝ) : 1 ≤ bridgeThreshold G ρ T :=
  (startBound_one T).trans (le_max_left _ _)

lemma gamma_eventually :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.Gamma (τ/2 + 1) ≤ 2 := by
  have hg : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun m => by norm_cast; simp)).continuousAt
  have ht : Tendsto (fun τ : ℝ => τ/2 + 1) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.div_const 2).add_const 1
  have hh := hg.tendsto.comp ht
  rw [Real.Gamma_one] at hh
  exact hh.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))

lemma cap_large_eventually (hρ : 0 < ρ) (A : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, A ≤ τ * Real.exp (ρ/τ) := by
  filter_upwards [self_mem_nhdsWithin,
    fixed_cap_eventually (half_pos hρ) (A / (ρ/2))] with τ ht ha
  change 0 < τ at ht
  have he : ρ/2 ≤ τ * Real.exp (ρ/2/τ) := by
    rw [mul_comm,← div_le_iff₀ ht]
    linarith [Real.add_one_le_exp (ρ/2/τ)]
  rw [show ρ/τ=ρ/2/τ+ρ/2/τ by ring,Real.exp_add,← mul_assoc]
  exact ((div_le_iff₀ (half_pos hρ)).mp ha).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left he (Real.exp_pos (ρ/2/τ)).le)

lemma weighted_cap_eventually (hρ : 0 < ρ) (hr : r < 2) (A : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, A * Real.exp (ρ/τ) ^ (r-(2-τ)) ≤ 1/2 := by
  have hv : 0 < (2-r)/2 := by linarith
  filter_upwards [Ioo_mem_nhdsGT hv, fixed_cap_eventually (mul_pos hρ hv) (2*A)]
    with τ ht ha
  have hm : 1 ≤ Real.exp (ρ/τ) := Real.one_le_exp (div_pos hρ ht.1).le
  have he : r-(2-τ) ≤ -((2-r)/2) := by linarith [ht.2]
  have hw := Real.rpow_le_rpow_of_exponent_le hm he
  rw [Real.rpow_neg (Real.exp_pos _).le,← Real.exp_mul (ρ/τ) ((2-r)/2),
    show ρ/τ*((2-r)/2)=ρ*((2-r)/2)/τ by ring] at hw
  have hp := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos
    (Real.exp_pos (ρ/τ)) (r-(2-τ))).le
  have hp' := mul_le_mul_of_nonneg_left hw (Real.exp_pos (ρ*((2-r)/2)/τ)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hp'
  linarith

structure PowerRange (α G ρ T r : ℝ) : Prop where
  alpha : 1 < α
  upper : α < 2
  large : 128 * G ≤ (2-α) * Real.exp (ρ/(2-α))
  gamma : Real.Gamma ((2-α)/2 + 1) ≤ 2
  region : ∀ κ : ℝ, 0 < κ → κ ≤ G → Region κ (Real.exp (ρ/(2-α))) (2-α) T G ρ
  step : ∀ κ : ℝ, 0 < κ → κ ≤ G →
    PowerStep α κ (Real.exp (ρ/(2-α))) T r (bridgeThreshold G ρ T)

theorem power_range_eventually (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hr : 1 < r) (hr' : r < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, PowerRange (2-τ) G ρ T r := by
  let D := bridgeThreshold G ρ T
  have hd : 0 < D := zero_lt_one.trans_le (bridgeThreshold_one _ _ _)
  have hc := NonlinearEW.Positive.badConstant_pos
    (show r-1 < 1 by linarith) hT
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (2-r)/9 by linarith),
    region_eventually hT hm,gamma_eventually,cap_large_eventually hρ (128*G),
    weighted_cap_eventually hρ hr' (8 * D * badConstant (r-1) T * G)]
    with τ hτ hu hg hM hw
  have ht := hτ.1
  have ht' := hτ.2
  have ha : r < 2-τ := by linarith
  constructor
  · exact hr.trans ha
  · linarith
  · rwa [sub_sub_cancel]
  · rwa [sub_sub_cancel]
  · rw [sub_sub_cancel]
    exact fun κ hk hG => hu _ _ hk hG (Real.one_le_exp (div_pos hρ ht).le) le_rfl
  · intro κ hk hG
    rw [sub_sub_cancel]
    refine ⟨hr,ha,bridgeThreshold_one _ _ _,?_,?_⟩
    · rw [div_le_iff₀ (sub_pos.mpr ha)]
      linarith
    · rw [badRate,show 1+(r-1)=r by ring]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG
          (show 0 ≤ 8 * D * badConstant (r-1) T by positivity)) (by positivity)).trans hw

theorem PowerRange.band (h : PowerRange α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (hb : 0 < b) (hL : b ≤ L)
    (he : α * β ^ α = κ * (2-α)^2) (hM : β * L = Real.exp (ρ/(2-α))) :
    BridgeBound N P (weight β b L) (mass α β b L) T r
      (ENNReal.ofReal (bridgeThreshold G ρ T)) := by
  have hd : PowerBand α β b L T κ G ρ :=
    ⟨by rw [hM]; exact h.region _ hk hG,hβ,hb,hL,he⟩
  have hs := h.step _ hk hG
  have hl := h.large
  rw [← hM] at hl hs
  exact hd.continuation hN hs (le_max_right _ _) (hd.start hN hl h.gamma
    (zero_le_one.trans hs.exponent.le) hs.below.le (le_max_left _ _))

end NonlinearEW.Ordered
