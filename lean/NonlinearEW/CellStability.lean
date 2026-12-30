import NonlinearEW.CellResponse
import NonlinearEW.CutoffVolterra

/-!
# Lᵖ stability for changes in the jump amplitudes

We keep the Poisson measure fixed and change the integrand. Overlapping
responses cost one extra factor of two in the p-power bound.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open White White.Cutoff
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Point} [IsSFiniteKernel N] {α β δ r c : ℝ} {D : Set Base}

variable {p L t : ℝ}

namespace Response
variable (a b : Response α)

def U := profileVersion α a.w 0 (fun _ : Base => 1) a.drift

def changeW (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal |a.fn z - b.fn z|

theorem change_meas : Measurable (a.changeW b) := (continuous_abs.measurable.comp (a.meas.sub b.meas)).ennreal_ofReal

lemma decomposed (hp : 1 < p) (hp2 : p < 2)
    (q : Base) (z : Point) (m : Config) :
    ‖fieldLink a.w 0 q a.U z m - fieldLink b.w 0 q b.U z m‖ₑ^p ≤
      2 * (‖fieldLink b.w 0 q (a.U-b.U) z m‖ₑ^p +
           ‖fieldLink (a.changeW b) 0 q a.U z m‖ₑ^p) := by
  let x := fieldLink b.w 0 q (a.U-b.U) z m
  let y := ((link heat a.w 0 q z).toReal - (link heat b.w 0 q z).toReal) * a.U (loc z) m
  have hx : fieldLink a.w 0 q a.U z m - fieldLink b.w 0 q b.U z m = x+y := by
    simp only [x,y,fieldLink,Pi.sub_apply,loc]
    ring
  have hy : ‖y‖ₑ = ‖fieldLink (a.changeW b) 0 q a.U z m‖ₑ := by
    have h : |(link heat a.w 0 q z).toReal - (link heat b.w 0 q z).toReal| =
        |(link heat (a.changeW b) 0 q z).toReal| := by
      simp only [link]
      split
      · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ← sub_mul,abs_mul,abs_mul]
        simp only [w,changeW,ENNReal.toReal_ofReal (a.nn _),ENNReal.toReal_ofReal (b.nn _),
          ENNReal.toReal_ofReal (abs_nonneg _),abs_abs]
      simp
    simp only [y,fieldLink,← ofReal_norm,Real.norm_eq_abs,abs_mul,h,loc]
  rw [hx, ← hy]
  exact sub_power_bound x y hp.le hp2.le

theorem U_meas : Measurable (uncurry a.U) :=
  measurable_profileVersion α a.wm _ _ measurable_const

omit [IsSFiniteKernel N] in
theorem value_eq (hN : SatisfiesMecke N P (intensity 2 α)) :
    ∀ᵐ ω ∂P, ∀ q, a.U q (N ω) = a.val (N ω) q := by
  filter_upwards [ae_finitize_eq hN] with ω hω
  intro q
  simp only [U,profileVersion,hω,val,series]

theorem past (q : Base) (z : Point) (m : Config) (h : q.1 ≤ z.1) :
    a.U q (m + Measure.dirac z) = a.U q m :=
  profileVersion_add_dirac _ _ _ _ _ q z m h

attribute [local irreducible] U sol

lemma comp_eq (hN : SatisfiesMecke N P (intensity 2 α)) (q : Base) (hq : 0 ≤ q.1) :
    ∀ᵐ ω ∂P, compInt (fieldLink a.w 0 q a.U) (intensity 2 α) (N ω) =
      a.U q (N ω) - 1 := by
  filter_upwards [ae_compInt_profile hN a.wm (isHarmonic_one 0)
    a.positive a.total q hq ENNReal.one_ne_top,ae_finitize_eq hN] with ω h hω
  unfold U
  rw [h]
  simp only [profileVersion,hω,ENNReal.toReal_one]

theorem step (hN : SatisfiesMecke N P (intensity 2 α))
    (hp : 1 < p) (hp2 : p < 2) (q : Base) (hq : 0 ≤ q.1) :
    moment N P p (a.U-b.U) q ≤ 8 * (
      (∫⁻ z, b.w z ^ p ∂levyMeasure α) * convolution p (moment N P p (a.U-b.U)) q +
      (∫⁻ z, a.changeW b z ^ p ∂levyMeasure α) * convolution p (moment N P p a.U) q) := by
  let J := fun f : Response α => fieldLink f.w 0 q f.U
  have hJ (f : Response α) : Measurable (uncurry (J f)) :=
    measurable_fieldLink f.wm _ _ f.U_meas
  have hP (f : Response α) : IsPredictableFun (J f) :=
    isPredictableFun_fieldLink _ _ _ f.past
  have hi (f : Response α) :
      (∫⁻ ω, ∫⁻ z, ‖J f z (N ω)‖ₑ ∂intensity 2 α ∂P) ≠ ∞ := by
    unfold J U
    exact lintegral_fieldLink_profile_ne_top hN f.wm (isHarmonic_one 0)
      f.positive f.total q ENNReal.one_ne_top
  have hd : Measurable (uncurry (a.U-b.U)) := a.U_meas.sub b.U_meas
  have hK := measurable_fieldLink b.wm 0 q hd
  have hp0 := zero_lt_one.trans hp
  have H := compInt_sub_bound hN (hJ a) (hJ b) (hP a) (hP b) (hi a)
    (hi b) hp hp2
  rw [show (8:ℝ≥0∞) = 4 * 2 by norm_num, mul_assoc]
  refine le_trans (le_trans ?_ H) (mul_le_mul' le_rfl ?_)
  · apply lintegral_mono_ae
    filter_upwards [a.comp_eq hN q hq,b.comp_eq hN q hq] with ω h₁ h₂
    rw [h₁,h₂,sub_sub_sub_cancel_right]
    exact le_rfl
  · have hi' (ω : Ω) : Measurable
        (fun z => ‖fieldLink b.w 0 q (a.U-b.U) z (N ω)‖ₑ^p) :=
      (hK.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const p
    have ho : Measurable (fun ω => ∫⁻ z, ‖fieldLink b.w 0 q (a.U-b.U)
        z (N ω)‖ₑ^p ∂intensity 2 α) :=
      (((measurable_comp_kernel (N := N) hK).comp measurable_swap).eNorm.pow_const p).lintegral_prod_right'
    refine (lintegral_mono (fun ω => lintegral_mono (fun z => a.decomposed b hp hp2 q z (N ω)))).trans ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,lintegral_add_left (hi' _)]
    rw [lintegral_add_left ho]
    exact mul_le_mul' le_rfl (add_le_add (lintegral_fieldLink_le b.wm _ _ hd hp0)
      (lintegral_fieldLink_le (a.change_meas b) _ _ a.U_meas hp0))

end Response
end NonlinearEW.Cells
