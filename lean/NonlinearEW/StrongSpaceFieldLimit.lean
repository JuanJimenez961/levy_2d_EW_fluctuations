import NonlinearEW.StrongSpaceField
import NonlinearEW.StrongSpaceScale

/-!
# Tightness in every localized negative Sobolev space at positive subcritical strength
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.Ordered NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
attribute [local irreducible] StablePAM.heat masked maskedSpatial evolve
variable {v : ℝ} {φ : Cutoff Space2}

variable {r G ρ T e t : ℝ}

lemma margin {g₀ : ℝ} (hg₀ : g₀ ∈ Ioo 0 Positive.critical) :
    ∃ G ρ : ℝ, g₀ < G ∧ 0 < ρ ∧ G * Real.exp ρ < Positive.critical := by
  obtain ⟨G,hG,hG'⟩ := exists_between hg₀.2
  have ht : Tendsto (fun u => G * Real.exp u) (𝓝[>] 0) (𝓝 G) := by
    simpa using ((Real.continuous_exp.continuousWithinAt :
      ContinuousWithinAt Real.exp (Ioi (0:ℝ)) 0).tendsto.const_mul G)
  obtain ⟨ρ,hρ,he⟩ := ((eventually_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hG'))).exists
  exact ⟨G,ρ,hG,hρ,he⟩

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ioo 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

omit hN in
lemma point_error (hv : Range v r) (hv' : v < e) (hρ : 0 < ρ) (G T : ℝ) (φ : Cutoff Space2) :
    Tendsto (fun n => lossConstant hv φ *
      (pointBound G ρ T (α n) v e * ‖(fluctScale (α n) (β n))⁻¹‖ₑ)) atTop (𝓝 0) := by
  have hc := exponentCost_pos (half_pos hρ) hv.lo hv'
  have hs := exp_over_scale ha hb (fun n => strength_pos (ha n) (hβ n)) h hg₀.1 hg hc
  have hu := ENNReal.tendsto_ofReal (hs.const_mul (powerSize G ρ T v e Profile.flat.size
    (Profile.flat.size^2 * (Positive.pointConstant G ρ T * G))))
  rw [mul_zero,ENNReal.ofReal_zero] at hu
  have ht := (ENNReal.continuous_const_mul (lossConstant_finite hv φ)).continuousAt.tendsto.comp hu
  simp only [mul_zero] at ht
  refine ht.congr fun n => ?_
  have h₀ := (inv_pos.mpr (fluctScale_pos (ha n) (hb n) (hβ n))).le
  rw [Function.comp_apply,pointBound,expBound,Real.eNorm_eq_ofReal h₀,←ENNReal.ofReal_mul' h₀,
    div_eq_mul_inv (Real.exp _),←mul_assoc (powerSize ..) (Real.exp _)]
  rfl

/-- Tightness for any versions of the localized, normalized predictable mild fields. -/
theorem field_tight (hr : 0 < r) (ht : 0 < t) {X : (n : ℕ) → Ω n → H^{-r}(Space2)}
    (hX : ∀ n, Version (P n) φ (mild (N n) (α n) (β n) ht) (X n)) :
    IsTightMeasureSet (range fun n => (P n).map (X n)) := by
  obtain ⟨G,ρ,hG,hρ,hm⟩ := margin hg₀
  obtain ⟨v,_,hv,_,_⟩ := ranges hr
  have hv' : v < startOrder v := by unfold startOrder; linarith [hv.hi]
  have he := point_error ha hb hβ h hg₀ hg hv hv' hρ G t φ
  refine tight_with_errors (F := heatInput hr φ ht) (C := ENNReal.ofReal (budget G ρ * 2))
    (fun n => (hX n).meas) ENNReal.ofReal_ne_top he ?_
  have hp := (tau_limit hb h).eventually
    (proposition_power (hg₀.1.trans hG) hρ ht hm hv.lo hv.hi)
  have hs := scale_ratio_limit ha hb (fun n => strength_pos (ha n) (hβ n)) h hg₀.1 hg
  filter_upwards [hp,hg.eventually (gt_mem_nhds hG),hs.eventually (gt_mem_nhds one_lt_two)]
    with n hp hg hs
  have hk := g_pos (hb n) (strength_pos (ha n) (hβ n))
  have H := hp (α n) (β n) _ rfl hk hg.le (hβ n) (by
    rw [g,div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr (hb n))).ne']
    rfl)
  exact dominated_field (hN n) (H.approximation _ ht le_rfl) hr hv hv' hs.le (hX n)

end NonlinearEW.StrongSpace
