import NonlinearEW.ExpansionSides

/-! An ordered double integral with uniformly bounded row and column energies. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
variable {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (hmax : b ≤ cutHeight β)

private lemma squares {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ≥0∞)
    {K : ℝ} (h : ∀ x, f x ≤ ENNReal.ofReal K) :
    (∫⁻ x, f x ^ 2 ∂μ) ≤ ENNReal.ofReal K * ∫⁻ x, f x ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => by dsimp only; rw [sq]; exact mul_le_mul' (h x) le_rfl

def fourthCost (X U V : ℝ) := 80^2 * (X^2 + U*X + U*X + V^2*X)

lemma fourthCost_nn {X U V : ℝ} (hx : 0 ≤ X) (hu : 0 ≤ U) :
    0 ≤ fourthCost X U V := by
  unfold fourthCost
  positivity

include hN in
lemma fourth {L : Z → Z → ℝ} {X U V : ℝ}
    (hL : Pair α L) (hx : 0 ≤ X) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hX : (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α ∂intensity 2 α) ≤ ENNReal.ofReal X)
    (hU : ∀ z, (∫⁻ y, ‖L z y‖ₑ ^ 2 ∂intensity 2 α) ≤ ENNReal.ofReal U ∧
      (∫⁻ y, ‖L y z‖ₑ ^ 2 ∂intensity 2 α) ≤ ENNReal.ofReal U)
    (hV : ∀ z y, |L z y| ≤ V) :
    (∫⁻ ω, ‖double α L (N ω)‖ₑ ^ 4 ∂P) ≤ ENNReal.ofReal (fourthCost X U V) := by
  have ha := Positive.Moment.double_fourth hN hL (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
  have hr := squares (μ:=intensity 2 α)
    (fun z => ∫⁻ y, ‖L z y‖ₑ^2 ∂intensity 2 α) (fun z => (hU z).1)
  have hc := squares (μ:=intensity 2 α)
    (fun z => ∫⁻ y, ‖L y z‖ₑ^2 ∂intensity 2 α) (fun z => (hU z).2)
  have he := lintegral_lintegral_swap (μ:=intensity 2 α) (ν:=intensity 2 α)
    (f:=fun z y => ‖L z y‖ₑ^2) (hL.meas.eNorm.pow_const _).aemeasurable
  have hr' := hr.trans (mul_le_mul' le_rfl hX)
  have hc' := hc.trans (mul_le_mul' le_rfl (he.symm.trans_le hX))
  have hq : (∫⁻ z, ∫⁻ y, ‖L z y‖ₑ^4 ∂intensity 2 α ∂intensity 2 α) ≤
      ENNReal.ofReal V^2 * ENNReal.ofReal X := by
    refine le_trans ?_ (mul_le_mul' le_rfl hX)
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro y
    dsimp only
    rw [show 4 = 2+2 from rfl,pow_add]
    have hvy : ‖L z y‖ₑ ≤ ENNReal.ofReal V := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hV z y)
    exact mul_le_mul' (pow_le_pow_left' hvy 2) le_rfl
  refine (ha.trans (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add
    (pow_le_pow_left' hX 2) hr') hc') hq))).trans_eq ?_
  unfold fourthCost
  simp (disch:=positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_pow,
    ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]

end NonlinearEW.Sharp.Expansion
