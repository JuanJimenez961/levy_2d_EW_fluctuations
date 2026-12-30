import NonlinearEW.OrderedLargePower

/-!
# Uniform moments of the full random transition density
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

omit [IsProbabilityMeasure P] in
lemma moment_limit {f : ℕ → Ω → ℝ} {F : Ω → ℝ}
    (hm : ∀ n, Measurable (f n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)))
    (hb : ∀ᶠ n in atTop, (∫⁻ ω, ‖f n ω‖ₑ ^ r ∂P) ≤ B) :
    (∫⁻ ω, ‖F ω‖ₑ ^ r ∂P) ≤ B := by
  have he := lintegral_liminf_le (μ:=P) (u:=atTop) (fun n => (hm n).eNorm.pow_const r)
  refine le_trans (lintegral_mono_ae ?_)
    (he.trans ((liminf_le_limsup).trans (limsup_le_of_le (h:=hb))))
  filter_upwards [ht] with ω hw
  exact (hw.eNorm.ennrpow_const r).liminf_eq.symm.le

theorem full_moment (hN : SatisfiesMecke N P (intensity 2 α))
    (hg : IsHarmonic heat volume s g) (ha : 1 < α) (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hq : s ≤ q.1) (hf : g q ≠ ∞) (hL : 0 < L)
    (hb : ∀ b, 0 < b → b ≤ L →
      (∫⁻ ω, upper α β b s g q (N ω) ^ r ∂P) ≤ B) :
    (∫⁻ ω, ‖full N α β s g q ω‖ₑ ^ r ∂P) ≤ B := by
  refine moment_limit (f:=upperStep N α β s g q)
    (fun _ => (measurable_upper hg.measurable q).ennreal_toReal)
    (upper_ae hN hg ha hβ hq hf) ?_
  filter_upwards [tendsto_invLevel.eventually_lt_const hL] with k hk
  refine le_trans (lintegral_mono fun ω => ?_) (hb _ (invLevel_pos k) hk.le)
  rw [upperStep,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hr

omit [IsProbabilityMeasure P] in
theorem normalized_moment {F : Ω → ℝ}
    (hu : u ≠ 0) (hu' : u ≠ ∞) (hr : 0 ≤ r)
    (hi : (∫⁻ ω, ‖F ω‖ₑ ^ r ∂P) ≤ B * u^r) :
    (∫⁻ ω, ‖F ω / u.toReal‖ₑ ^ r ∂P) ≤ B := by
  have h₁ := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hu) hr).ne'
  have h₂ := ENNReal.rpow_ne_top_of_nonneg hr hu'
  rw [← ENNReal.mul_le_mul_iff_left h₁ h₂,← lintegral_mul_const' _ _ h₂]
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hi
  have hn (v : ℝ) : ‖v / u.toReal‖ₑ * u = ‖v‖ₑ := by
    calc
      _ = ‖v / u.toReal * u.toReal‖ₑ := by
        rw [eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hu']
      _ = _ := by rw [div_mul_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨hu,hu'⟩)]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hr,hn]

namespace PowerWindow

theorem kernel_moment (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1 - s ≤ T) :
    (∫⁻ ω, ‖kernel N α β s y q ω‖ₑ ^ r ∂P) ≤
      ENNReal.ofReal (uniformMoment G ρ T) * heat (q.1-s) q.2 y ^ r :=
  full_moment hN (g:=kprof heat s y) (isHarmonic_heat s y) h.alpha hβ.le
    (zero_le_one.trans h.exponent.le) hq.le (heat_finite _ _ _)
    (physicalCap_pos hβ α ρ) (fun _ hb hL => h.upper_bound hN hk hG hβ he hb hL s y q hq hT)

theorem ratio_moment (h : PowerWindow α G ρ T r)
    (hN : SatisfiesMecke N P (intensity 2 α))
    (hk : 0 < κ) (hG : κ ≤ G) (hβ : 0 < β) (he : α*β^α = κ*(2-α)^2)
    (y : Fin 2 → ℝ) (hq : s < q.1) (hT : q.1 - s ≤ T) :
    (∫⁻ ω, ‖ratio N α β s y q ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (uniformMoment G ρ T) :=
  normalized_moment (heat_ne_zero (sub_pos.mpr hq) _ _) (heat_finite _ _ _)
    (zero_le_one.trans h.exponent.le) (h.kernel_moment hN hk hG hβ he y hq hT)

end PowerWindow

/-- The threshold for τ is uniform in the probability space, law and kernel.
The intensity varies with α, so the Mecke hypothesis is imposed inside the limit. -/
theorem uniform_bridge_power (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hr : 1 < r) (hr' : r < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N],
      SatisfiesMecke N P (intensity 2 α) →
      ∀ (s : ℝ) (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)), s < q.1 → q.1-s ≤ T →
        (∫⁻ ω, ‖ratio N α β s y q ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (uniformMoment G ρ T) := by
  filter_upwards [power_window_eventually hG hρ hT hm hr hr'] with τ h
  intro α β κ hτ hk hk' hβ he Ω _ P _ N _ hN s y q hq ht
  rw [← hτ,sub_sub_cancel] at h
  rw [← hτ] at he
  exact h.ratio_moment hN hk hk' hβ he y hq ht

end NonlinearEW.Ordered
