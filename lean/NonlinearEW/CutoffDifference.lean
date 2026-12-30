import NonlinearEW.PAMLimit
import StablePAM.Moments.WeightedVolterra

/-!
# Nested lower cutoffs below an arbitrary upper mark

We use the compensated equation for the positive series. On the common mark
band the integrand of the difference contains the difference of the fields.
On the new band it contains just the finer field. The supports are disjoint,
so we can add the energies before applying the uniform Poisson inequality.

This extends the unit-band argument of StablePAM.Moments.SmallMarkDifference.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff

/-- The measurable configuration version of the series on `(b,L]`. -/
def field (m : Profile) (α β b L : ℝ) : SpaceTime 2 → Env → ℝ :=
  profileVersion α (weight β b L) 0 m.val (mass α β b L)

theorem field_meas (m : Profile) :
    Measurable (uncurry (field m α β b L)) :=
  measurable_profileVersion _ (measurable_weight _ _ _) _ _ m.heatFlow.measurable

theorem field_past (m : Profile) (q : SpaceTime 2) (z : Atom (Space 2)) (n : Env)
    (h : q.1 ≤ z.1) : field m α β b L q (n + Measure.dirac z) = field m α β b L q n :=
  profileVersion_add_dirac _ _ _ _ _ q z n h

def moment (N : Kernel Ω (Atom (Space 2))) (P : Measure Ω) (p : ℝ)
    (F : SpaceTime 2 → Env → ℝ) (q : SpaceTime 2) : ℝ≥0∞ :=
  ∫⁻ ω, ‖F q (N ω)‖ₑ^p ∂P

def convolution (p : ℝ) (f : SpaceTime 2 → ℝ≥0∞) (q : SpaceTime 2) : ℝ≥0∞ :=
  ∫⁻ s in Ioo (0:ℝ) q.1, ∫⁻ y, heat (q.1-s) q.2 y^p * f (s,y)

/-- Integrate the two disjoint pieces of the difference separately. -/
private lemma split_link (β : ℝ) (hab : a ≤ b) (hb : b ≤ L) (hp : 0 < p)
    (q : SpaceTime 2) (U V : SpaceTime 2 → Env → ℝ) (z : Atom (Space 2)) (n : Env) :
    ‖fieldLink (weight β a L) 0 q U z n - fieldLink (weight β b L) 0 q V z n‖ₑ^p =
    ‖fieldLink (weight β b L) 0 q (U-V) z n‖ₑ^p +
    ‖fieldLink (weight β a b) 0 q U z n‖ₑ^p := by
  by_cases h : z.2.2 ≤ b
  · have h₁ : weight β b L z.2.2 = 0 := indicator_of_notMem
      (fun e : z.2.2 ∈ Ioc b L => (not_lt.mpr h) e.1) _
    have h₂ : weight β a L z.2.2 = weight β a b z.2.2 := by
      simp only [weight, indicator, mem_Ioc, h, h.trans hb]
    simp [fieldLink, link, h₁, h₂, ENNReal.zero_rpow_of_pos hp]
  · have h₁ : weight β a b z.2.2 = 0 := indicator_of_notMem
      (fun e : z.2.2 ∈ Ioc a b => h e.2) _
    have h₂ : weight β a L z.2.2 = weight β b L z.2.2 := by
      simp only [weight, indicator, mem_Ioc, not_le.mp h, hab.trans_lt (not_le.mp h)]
    simp [fieldLink, link, h₁, h₂, mul_sub, ENNReal.zero_rpow_of_pos hp]

lemma compInt_sub_bound (hN : SatisfiesMecke N P (intensity 2 α))
    {F G : Atom (Space 2) → Env → ℝ}
    (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G))
    (hFp : IsPredictableFun F) (hGp : IsPredictableFun G)
    (hiF : (∫⁻ ω, ∫⁻ z, ‖F z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞)
    (hiG : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞)
    (hp : 1 < p) (hp2 : p < 2) :
    (∫⁻ ω, ‖compInt F (intensity 2 α) (N ω) - compInt G (intensity 2 α) (N ω)‖ₑ^p ∂P) ≤
    4 * ∫⁻ ω, ∫⁻ z, ‖F z (N ω) - G z (N ω)‖ₑ^p ∂intensity 2 α ∂P := by
  let M := meckeOn_of_satisfiesMecke hN univ
  let D := fun z n => F z n - G z n
  have hD : Measurable (uncurry D) := hF.sub hG
  have hDp : IsPredictableFun D := fun z z' n hz =>
    congrArg₂ (· - ·) (hFp z z' n hz) (hGp z z' n hz)
  have hiD : (∫⁻ ω, ∫⁻ z, ‖D z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hiF,hiG⟩) ?_
    have hm : Measurable (fun ω => ∫⁻ z, ‖F z (N ω)‖ₑ ∂intensity 2 α) :=
      ((measurable_comp_kernel (N := N) hF).comp measurable_swap).eNorm.lintegral_prod_right'
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun ω => ?_
    have hs : Measurable (fun z => F z (N ω)) := hF.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_add_left hs.eNorm]
    exact lintegral_mono fun _ => eNorm_sub_le
  apply le_trans _ (compInt_uniform M hD hDp hiD hp hp2)
  apply lintegral_mono_ae
  filter_upwards [ae_integrable_of_mecke M hF (by simp) hFp hiF,
    ae_integrable_of_mecke M hG (by simp) hGp hiG] with ω hf hg
  rw [show compInt D _ (N ω) = _ from compInt_sub hf.1 hg.1 hf.2 hg.2]

attribute [local irreducible] sol profileVersion

/-- One step for the p-th moment of the difference of two series solutions. -/
theorem difference_step (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ L)
    (hp : 1 < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    let U := field m α β a L
    let D := U - field m α β b L
    moment N P p D q ≤ 4 * (
      (∫⁻ z, weight β b L z ^ p ∂levyMeasure α) * convolution p (moment N P p D) q +
      (∫⁻ z, weight β a b z ^ p ∂levyMeasure α) * convolution p (moment N P p U) q) := by
  let U := field m α β a L
  let V := field m α β b L
  let J := fun c => fieldLink (weight β c L) 0 q (field m α β c L)
  have hJ (c : ℝ) : Measurable (uncurry (J c)) :=
    measurable_fieldLink (measurable_weight _ _ _) _ _ (field_meas m)
  have hP (c : ℝ) : IsPredictableFun (J c) :=
    isPredictableFun_fieldLink _ _ _ (field_past m)
  have hi (c : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
      (∫⁻ ω, ∫⁻ z, ‖J c z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ :=
    lintegral_fieldLink_profile_ne_top hN (measurable_weight _ _ _) m.heatFlow
      (mass_nonneg hα hβ hc hcL) (lintegral_weight hα hβ hc hcL) q (m.finite q hq)
  have he (c : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
      ∀ᵐ ω ∂P, compInt (J c) (intensity 2 α) (N ω) = field m α β c L q (N ω) - m.real q := by
    filter_upwards [ae_compInt_profile hN (measurable_weight _ _ _) m.heatFlow
      (mass_nonneg hα hβ hc hcL) (lintegral_weight hα hβ hc hcL) q hq (m.finite q hq),
      ae_finitize_eq hN] with ω h hω
    rw [show compInt (J c) _ (N ω) = _ from h]
    simp only [field, profileVersion, hω, Profile.real]
  have hd : Measurable (uncurry (U-V)) := (field_meas m).sub (field_meas m)
  have hK := measurable_fieldLink (measurable_weight β b L) 0 q hd
  have hp0 := zero_lt_one.trans hp
  have H := compInt_sub_bound hN (hJ a) (hJ b) (hP a) (hP b) (hi a ha (hab.trans hb))
    (hi b (ha.trans_le hab) hb) hp hp2
  refine le_trans (le_trans ?_ H) (mul_le_mul' le_rfl ?_)
  · apply lintegral_mono_ae
    filter_upwards [he a ha (hab.trans hb), he b (ha.trans_le hab) hb] with ω h₁ h₂
    rw [h₁,h₂,sub_sub_sub_cancel_right]
    exact le_rfl
  · have hi' (ω : Ω) : Measurable
        (fun z => ‖fieldLink (weight β b L) 0 q (U-V) z (N ω)‖ₑ^p) :=
      (hK.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const p
    have ho : Measurable (fun ω => ∫⁻ z, ‖fieldLink (weight β b L) 0 q (U-V)
        z (N ω)‖ₑ^p ∂intensity 2 α) :=
      (((measurable_comp_kernel (N := N) hK).comp measurable_swap).eNorm.pow_const p).lintegral_prod_right'
    change (∫⁻ ω, ∫⁻ z, ‖fieldLink (weight β a L) 0 q U z (N ω) -
      fieldLink (weight β b L) 0 q V z (N ω)‖ₑ^p ∂intensity 2 α ∂P) ≤ _
    simp_rw [split_link β hab hb hp0, lintegral_add_left (hi' _)]
    rw [lintegral_add_left ho]
    exact add_le_add (lintegral_fieldLink_le (measurable_weight _ _ _) _ _ hd hp0)
      (lintegral_fieldLink_le (measurable_weight _ _ _) _ _ (field_meas m) hp0)

end Cutoff
end NonlinearEW.White
