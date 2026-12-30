import NonlinearEW.SharpSecondThinRows
import NonlinearEW.PositiveDoubleFourth

/-!
# The fourth moment of the ordered witness
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)
namespace Thin

variable {d r : ℝ}

variable {G : ℝ}

lemma box_fourth {F : Z → Z → ℝ} {A : Set Z} (hF : Box α F A C) :
    (∫⁻ z, ∫⁻ y, ‖F z y‖ₑ^4 ∂intensity 2 α ∂intensity 2 α) ≤
      ENNReal.ofReal C ^ 2 * ∫⁻ z, ∫⁻ y, ‖F z y‖ₑ^2 ∂intensity 2 α ∂intensity 2 α := by
  have ht : ENNReal.ofReal C ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [←lintegral_const_mul' _ _ ht]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [←lintegral_const_mul' _ _ ht]
  refine lintegral_mono fun y => ?_
  dsimp only
  rw [show (4:ℕ) = 2+2 by decide,pow_add]
  apply mul_le_mul_left
  apply pow_le_pow_left₀ zero_le
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hF.bounded z y)

def fourthCost (C r : ℝ) :=
  80^2 * ((rowCost D C * volumeCost D r)^2 + rowCost D C ^ 2 * volumeCost D r +
    rowCost D C ^ 2 * volumeCost D r + D.bound^2 * (rowCost D C * volumeCost D r))

lemma fourthCost_nn (hC : 0 ≤ C) (r : ℝ) : 0 ≤ fourthCost D C r := by
  have hr : 0 ≤ volumeCost D r := ENNReal.toReal_nonneg
  have := rowCost_nn D hC
  unfold fourthCost
  positivity

lemma fourthCost_en (hC : 0 ≤ C) (hG : 0 ≤ G) (r : ℝ) :
    ENNReal.ofReal (fourthCost D C r * G^2) =
      80^2 * ((ENNReal.ofReal (rowCost D C * G) * ENNReal.ofReal (volumeCost D r))^2 +
        ENNReal.ofReal (rowCost D C * G)^2 * ENNReal.ofReal (volumeCost D r) +
        ENNReal.ofReal (rowCost D C * G)^2 * ENNReal.ofReal (volumeCost D r) +
        ENNReal.ofReal (D.bound^2 * G) *
          (ENNReal.ofReal (rowCost D C * G) * ENNReal.ofReal (volumeCost D r))) := by
  have hr : 0 ≤ volumeCost D r := ENNReal.toReal_nonneg
  have := rowCost_nn D hC
  rw [show fourthCost D C r * G^2 = 80^2 *
    (((rowCost D C * G) * volumeCost D r)^2 + (rowCost D C * G)^2 * volumeCost D r +
    (rowCost D C * G)^2 * volumeCost D r +
    D.bound^2 * G * ((rowCost D C * G) * volumeCost D r)) by unfold fourthCost; ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity)]
  norm_num [ENNReal.ofReal_pow (mul_nonneg this hG), ENNReal.ofReal_mul (mul_nonneg this hG),
    ENNReal.ofReal_mul (mul_nonneg (sq_nonneg D.bound) hG), ENNReal.ofReal_mul (sq_nonneg D.bound)]



lemma fourth_en (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 < a) (hab : a ≤ b) (hmax : b ≤ cutHeight β)
    (hs : fluctScale α β ≤ 1) (hG : fluctScale α β ^ 2 ≤ G)
    (hC : 0 ≤ C) (hc : cost α β (mid α) D.t ≤ C*G)
    (hd : 0 < d) (hb : level α ≤ b) (r : ℝ) :
    (∫⁻ ω, ‖double α (L D α β a b d r) (N ω)‖ₑ^4 ∂P) ≤
      ENNReal.ofReal (fourthCost D C r * G^2) := by
  have hL := box D hα h₂ hβ ha hd hb r
  have ho : ∀ z y : Z, z.1 ≤ y.1 → L D α β a b d r z y = 0 := by
    intro z y h
    exact (L_cut D α β a b d r z y).elim id (fun hv =>
      hv.trans (K_before D α β a b z y h))
  have hr := row_estimates D hα h₂ hβ ha hab hmax hs hc hd hb r
  obtain ⟨h₁,h₂'⟩ := row_integrals D hα h₂ ha.le (fun z => (hr z).1)
  have h₃ := (row_integrals D hα h₂ ha.le (fun z => (hr z).2)).2
  have h₄ : ENNReal.ofReal (D.bound * fluctScale α β) ^ 2 ≤ ENNReal.ofReal (D.bound^2*G) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg (bound_nn D) (fluctScale_pos hα h₂ hβ).le),mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hG (sq_nonneg _))
  rw [fourthCost_en D hC ((sq_nonneg _).trans hG)]
  refine (Positive.Moment.double_fourth hN (hL.pair ho) (hL.mixed 2 (by decide))).trans ?_
  exact mul_le_mul_right (add_le_add (add_le_add (add_le_add
    (pow_le_pow_left₀ zero_le h₁ 2) h₂') h₃) ((box_fourth hL).trans (mul_le_mul' h₄ h₁))) _

lemma fourth (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)
    (ha : 0 < a) (hab : a ≤ b) (hmax : b ≤ cutHeight β)
    (hs : fluctScale α β ≤ 1) (hG : fluctScale α β ^ 2 ≤ G)
    (hC : 0 ≤ C) (hc : cost α β (mid α) D.t ≤ C*G)
    (hd : 0 < d) (hb : level α ≤ b) (r : ℝ) :
    Power P 4 (fun ω => double α (L D α β a b d r) (N ω)) (fourthCost D C r * G^2) := by
  apply Power.of_lintegral (double_meas α (L_meas D ..)) (by norm_num)
    (mul_nonneg (fourthCost_nn D hC _) (sq_nonneg G))
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num]
  simp_rw [ENNReal.rpow_natCast]
  exact fourth_en D hN hα h₂ hβ ha hab hmax hs hG hC hc hd hb r


end Thin

end NonlinearEW.Sharp
