import NonlinearEW.SobolevBand

/-!
# Mean comparison of the full spatial field with its linear convolution

The three error terms are the discarded high jumps of the nonlinear
field, the nonlinear remainder on the band, and the discarded high jumps
of the linear convolution. All bounds are uniform in the lower cutoff.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White
open NonlinearEW.Hilbert

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}

omit [IsProbabilityMeasure P] in
lemma mean_pass {E : Type*} [NormedAddCommGroup E] {X Y : Ω → E} {U V : ℕ → Ω → E}
    {B : ℝ≥0∞} (hX : Tendsto (fun k => eLpNorm (U k - X) 1 P) atTop (𝓝 0))
    (hY : Tendsto (fun k => eLpNorm (V k - Y) 1 P) atTop (𝓝 0))
    (h : ∀ k, eLpNorm (U k - V k) 1 P ≤ B) : eLpNorm (X - Y) 1 P ≤ B := by
  have ht := ((tendsto_const_nhds (x:=B)).add hY).add hX
  rw [add_zero,add_zero] at ht
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro k
  rw [show X - Y = (U k - V k + (V k - Y)) - (U k - X) by abel]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add
    ((eLpNorm_add_le le_rfl).trans (add_le_add (h k) le_rfl)) le_rfl)

/-- Actual centered flat solution divided by the EW scale. -/
def normalized (N : Kernel Ω Profile.Z) (α β T : ℝ) (ω : Ω) (x : Space 2) :=
  (fluctScale α β)⁻¹ * field N α β T ω x

lemma normalized_meas : Measurable (uncurry (normalized N α β T)) :=
  measurable_const.mul field_meas

def comparisonCost (he : Range e r) (hr : 0 < r) (φ : Cutoff Space2)
    (ht : 0 < T) (α β : ℝ) :=
  he.cost φ (ENNReal.ofReal (High.normalizedDeletion α β e T)) +
    (ENNReal.ofReal ((heatInput hr φ ht).remainderCost α β T) +
     ENNReal.ofReal ((heatInput hr φ ht).largeCost α β))

namespace Row

variable (h : Row N P α β e T)
include h

lemma normalized_version (he : Range e r) (φ : Cutoff Space2) :
    ∃ X : Ω → H^{-r}(Space2), Version P φ (normalized N α β T) X := by
  obtain ⟨V,hV⟩ := h.field_version he φ
  exact ⟨_,hV.smul _⟩

lemma finite_comparison (he : Range e r) (hr : 0 < r) (k : ℕ)
    {X : Ω → H^{-r}(Space2)} (hX : Version P φ (stepField N α β T k) X) :
    eLpNorm ((fluctScale α β)⁻¹ • X - (heatInput hr φ h.time).cut α N (invLevel k)) 1 P ≤
      comparisonCost he hr φ h.time α β := by
  let F := heatInput hr φ h.time
  let A := fluctScale α β
  let U := F.remainder N α β (invLevel k) T
  let V := F.cut α N (cutHeight β)
  let Z := F.cut α N (invLevel k)
  let Y := F.bandApprox N α β (invLevel k) T
  have hY : Version P φ (bandField N α β T k) Y := by
    obtain ⟨Y',hY'⟩ := h.band_version he φ k
    refine ⟨F.bandApprox_meas _ _ _ _,?_⟩
    filter_upwards [h.band_eq hr k hY',hY'.rep] with ω hω hi
    rw [hω] at hi
    exact hi
  have hnorm : A⁻¹ • X - Z = A⁻¹ • (X-Y) + (A⁻¹ • U - V) := by
    have hy : Y = U + A • (Z-V) := rfl
    have hA : A ≠ 0 := h.scale.ne'
    rw [hy,smul_sub,smul_add,inv_smul_smul₀ hA]
    abel
  rw [hnorm]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_
    ((eLpNorm_sub_le le_rfl).trans (add_le_add ?_ ?_)))
  · rw [eLpNorm_one_eq_lintegral_eNorm ((hX.meas.sub hY.meas).const_smul
      (fluctScale α β)⁻¹).aestronglyMeasurable]
    exact h.deletion_bound he k hX hY
  · have hm : Measurable U := F.remainder_meas _ _ _ _
    rw [eLpNorm_one_eq_lintegral_eNorm (hm.const_smul A⁻¹).aestronglyMeasurable]
    exact F.remainder_bound h.mecke h.left h.right h.beta (invLevel_pos k)
      (inverse_le β k) h.adm.cost_small h.time.le
  · have hm : Measurable V := F.cut_meas _ _
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    exact F.large_bound h.mecke h.left h.right h.beta

theorem comparison (he : Range e r) (hl : Range ℓ r) (hle : ℓ < e) (hr : 0 < r)
    {X Y : Ω → H^{-r}(Space2)} (hX : Version P φ (normalized N α β T) X)
    (hY : Hilbert.IsIntegral (heatInput hr φ h.time) α N P Y) :
    eLpNorm (X - Y) 1 P ≤ comparisonCost he hr φ h.time α β := by
  choose U hU using h.step_version he φ
  obtain ⟨V,hV⟩ := h.field_version he φ
  have heq : X =ᵐ[P] (fluctScale α β)⁻¹ • V := hX.unique (hV.smul _)
  rw [eLpNorm_congr_ae (heq.sub (EventuallyEq.refl _ Y))]
  refine mean_pass ?_ ((hY.eLpNorm_approx h.mecke h.left).comp inverse_levels)
    (fun k => h.finite_comparison he hr k (hU k))
  have ht := ENNReal.Tendsto.const_mul (a:=‖(fluctScale α β)⁻¹‖ₑ)
    (h.lower_limit hl hle hV hU) (Or.inr eNorm_ne_top)
  rw [mul_zero] at ht
  refine ht.congr (fun k => ?_)
  rw [← smul_sub,eLpNorm_const_smul,
    eLpNorm_one_eq_lintegral_eNorm ((hU k).meas.sub hV.meas).aestronglyMeasurable]
  rfl

end Row

section Limits

variable {α β : ℕ → ℝ}

theorem comparisonCost_limit (he : Range e r) (hr : 0 < r) (φ : Cutoff Space2)
    (ht : 0 < T) (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    Tendsto (fun n => comparisonCost he hr φ ht (α n) (β n)) atTop (𝓝 0) := by
  let F := heatInput hr φ ht
  have h₁ := ENNReal.tendsto_ofReal (High.normalizedDeletion_limit ha h₂ hβ h hg he.hi T)
  have h₂' := ENNReal.tendsto_ofReal (F.remainderCost_limit ha h₂ hβ h ht hg)
  have h₃ := ENNReal.tendsto_ofReal (F.largeCost_limit ha h₂ hβ h hg)
  rw [ENNReal.ofReal_zero] at h₁ h₂' h₃
  have hh := (he.cost_limit φ h₁).add (h₂'.add h₃)
  rw [zero_add,zero_add] at hh
  exact hh

end Limits
end Planar
end NonlinearEW.Sobolev
