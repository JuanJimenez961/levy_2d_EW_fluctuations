import NonlinearEW.PositiveMomentField

/-!
# Absorbing the mixed term

On bounded supports the first moment of the square is finite. We prove
this before rearranging the fourth-moment inequality.
-/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {F G : Input d}

variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [SFinite ν]
    {L : A → Input d}

private theorem absorb_real {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : a ≤ 4 * (2*d+b+c)) (hd : d^2 ≤ a*c) : a ≤ 80 * (c+b) := by
  have he : 16*d ≤ a+64*c := by
    have h₁ : (16*d)^2 ≤ (a+64*c)^2 := by nlinarith [sq_nonneg (a-64*c)]
    exact le_of_sq_le_sq h₁ (by positivity)
  linarith

theorem absorb {a b c d : ℝ≥0∞} (hf : d ≠ ∞)
    (h : a ≤ 4 * (2*d+b+c)) (hd : d^2 ≤ a*c) : a ≤ 80 * (c+b) := by
  by_cases hcb : c+b = ∞
  · rw [hcb,ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨hc,hb⟩ := ENNReal.add_ne_top.mp hcb
  have hf' : 2*d+b ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf,hb⟩
  have hu : 4 * (2*d+b+c) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hf',hc⟩)
  have ha := ne_top_of_le_ne_top hu h
  have h' := ENNReal.toReal_mono hu h
  have hd' := ENNReal.toReal_mono (ENNReal.mul_ne_top ha hc) hd
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul] at hd'
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hf' hc,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf) hb,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat] at h'
  rw [← ENNReal.toReal_le_toReal ha (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hcb),
    ENNReal.toReal_mul,ENNReal.toReal_add hc hb,ENNReal.toReal_ofNat]
  exact absorb_real ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg h' hd'

theorem output_integral (hN : SatisfiesMecke N P (intensity d α)) (ν : Measure A) [SFinite ν]
    (h : Joint L) (hd : ∀ᵐ a ∂ν, PredictableDomain N P (intensity d α) (L a)) :
    (∫⁻ ω, ∫⁻ a, out α L N ω a ∂ν ∂P) = ∫⁻ ω, ∫⁻ a, row α L N ω a ∂ν ∂P := by
  conv_lhs => rw [lintegral_lintegral_swap (h.out_meas α N).aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap (h.row_meas α N).aemeasurable]
  exact lintegral_congr_ae (hd.mono (fun _ h => (h.one_step hN).2.1))

theorem bounded_fourth (hN : SatisfiesMecke N P (intensity d α)) (ν : Measure A) [SFinite ν]
    {S : Set (Jump d)} {B : ℝ} (h : Joint L) (hb : ∀ a, BoundedField α S B (L a))
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hk : ∀ ω, (∫⁻ a, row α L N ω a ∂ν) ≤ K) :
    (∫⁻ ω, (∫⁻ a, out α L N ω a ∂ν)^2 ∂P) ≤
    80 * ((∫⁻ ω, (∫⁻ a, row α L N ω a ∂ν)^2 ∂P) +
      (∫⁻ v, (∫⁻ a, cell L N v a ∂ν)^2 ∂P.prod (intensity d α))) := by
  refine absorb ?_ (total_mixed hN ν h hb)
    (square_integral_mul (h.out_meas α N).lintegral_prod_right
      (h.row_meas α N).lintegral_prod_right)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hK) ?_
  refine (lintegral_mono (fun ω => mul_le_mul' le_rfl (hk ω))).trans ?_
  rw [lintegral_mul_const' _ _ hK,output_integral hN ν h (ae_of_all _ fun a => (hb a).domain)]
  exact mul_le_mul' ((lintegral_mono hk).trans_eq (by simp)) le_rfl

end NonlinearEW.Positive.Moment
