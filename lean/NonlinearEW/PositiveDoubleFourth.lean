import NonlinearEW.PositiveFourth
import NonlinearEW.SharpSecondPair

/-!
# Fourth moment of a deterministic double integral

The common jumps are either absent, in the first coordinate, in the
second coordinate, or in both. The result is on the intersection of
the first and second moment domains.
-/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Moment
open NonlinearEW.Compensator
open NonlinearEW.Ordered (PredictableDomain)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α : ℝ} {L : Jump 2 → Jump 2 → ℝ}

attribute [local irreducible] compInt

omit [IsSFiniteKernel N] in
theorem det_domain {f : Jump 2 → ℝ} (h : Ordered.Domain (intensity 2 α) f) :
    PredictableDomain N P (intensity 2 α) (fun z _ => f z) := by
  refine ⟨h.meas.comp measurable_fst, fun _ _ _ _ => rfl,?_,?_⟩
  · simpa only [lintegral_const,measure_univ,mul_one] using h.first
  · simpa only [lintegral_const,measure_univ,mul_one] using h.second

theorem double_rows (hL : Sharp.Pair α L)
    (h₂ : (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α) ≠ ∞) :
    ∀ᵐ z ∂intensity 2 α, Ordered.Domain (intensity 2 α) (L z) := by
  have hm : Measurable fun z => ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α :=
    (hL.meas.eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  filter_upwards [hL.integ.prod_right_ae,ae_lt_top hm h₂] with z hi hs
  exact Ordered.Domain.of_moments (hL.row z) hi.hasFiniteIntegral.ne hs.ne

theorem double_isometry (hN : SatisfiesMecke N P (intensity 2 α))
    (hL : Sharp.Pair α L)
    (hd : ∀ᵐ z ∂intensity 2 α, Ordered.Domain (intensity 2 α) (L z)) :
    (∫⁻ ω, ∫⁻ z, ‖Sharp.innerJump α L z (N ω)‖ₑ ^ 2 ∂intensity 2 α ∂P) =
      ∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α := by
  have hm : Measurable (uncurry (fun z ω => ‖Sharp.innerJump α L z (N ω)‖ₑ ^ 2)) :=
    (measurable_comp_kernel (hL.first hN).meas).eNorm.pow_const _
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hd] with z hz
  have he := (PredictableDomain.one_step hN (det_domain hz)).2.1
  rw [lintegral_const,measure_univ,mul_one] at he
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  rw [Sharp.innerJump,hω]
  rfl

theorem double_variance_fourth (hN : SatisfiesMecke N P (intensity 2 α))
    (hL : Sharp.Pair α L)
    (hd : ∀ᵐ z ∂intensity 2 α, Ordered.Domain (intensity 2 α) (L z)) :
    (∫⁻ ω, (∫⁻ z, ‖Sharp.innerJump α L z (N ω)‖ₑ ^ 2 ∂intensity 2 α)^2 ∂P) ≤
      80 * ((∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α)^2 +
        ∫⁻ y, (∫⁻ z, ‖L z y‖ₑ ^ 2 ∂intensity 2 α)^2 ∂intensity 2 α) := by
  refine le_of_eq_of_le ?_ (deterministic_fourth hN (intensity 2 α) hL.meas hd)
  apply lintegral_congr_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  simp only [Sharp.innerJump,hω,Sharp.single]


theorem double_jump_fourth (hN : SatisfiesMecke N P (intensity 2 α))
    (hL : Sharp.Pair α L)
    (hd : ∀ᵐ z ∂intensity 2 α, Ordered.Domain (intensity 2 α) (L z)) :
    (∫⁻ z, ∫⁻ ω, ‖Sharp.innerJump α L z (N ω)‖ₑ ^ 4 ∂P ∂intensity 2 α) ≤
      80 * ((∫⁻ z, (∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α)^2 ∂intensity 2 α) +
        ∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 4 ∂intensity 2 α ∂intensity 2 α) := by
  have hm : Measurable fun z => ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α :=
    (hL.meas.eNorm.pow_const (2:ℕ)).lintegral_prod_right'
  rw [← lintegral_add_left (hm.pow_const (2:ℕ)),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hd] with z hz
  have he := scalar_fourth hN (det_domain hz)
  simp only [lintegral_const,measure_univ,mul_one] at he
  refine le_of_eq_of_le ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  rw [Sharp.innerJump,hω]
  rfl

theorem double_fourth (hN : SatisfiesMecke N P (intensity 2 α)) (hL : Sharp.Pair α L)
    (h₂ : (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α) ≠ ∞) :
    (∫⁻ ω, ‖Sharp.double α L (N ω)‖ₑ ^ 4 ∂P) ≤
      80 ^ 2 * ((∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α)^2 +
        (∫⁻ z, (∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α)^2 ∂intensity 2 α) +
        (∫⁻ y, (∫⁻ z, ‖L z y‖ₑ ^ 2 ∂intensity 2 α)^2 ∂intensity 2 α) +
        ∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 4 ∂intensity 2 α ∂intensity 2 α) := by
  have hd := double_rows hL h₂
  have hi := hL.first hN
  have hp : PredictableDomain N P (intensity 2 α) (Sharp.innerJump α L) :=
    ⟨hi.meas,hi.pred,hi.finite,(double_isometry hN hL hd).trans_ne h₂⟩
  refine (scalar_fourth hN hp).trans ((mul_le_mul_right
    (add_le_add (double_variance_fourth hN hL hd) (double_jump_fourth hN hL hd)) _).trans ?_)
  exact le_of_eq (by ring)

end NonlinearEW.Positive.Moment
