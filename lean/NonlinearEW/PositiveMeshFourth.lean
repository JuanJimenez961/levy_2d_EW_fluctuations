import NonlinearEW.PositiveMesh

/-!
# Polynomially small fourth-moment sum
-/
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive
variable {κ M τ t G ρ b R z q K H U A D E c₀ : ℝ} {m J : ℕ}


def orderBase (G ρ M : ℝ) := M^2 * (1+8*buffer G ρ)

theorem orderBase_ge (hG : 0 < G) (hρ : G * exp ρ < critical) (hM : 1 ≤ M) :
    1 ≤ orderBase G ρ M :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM)
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (buffer_inside hG hρ).1.le))

theorem Region.orderBase_bound (w : Region κ M τ t G ρ) :
    M^2 * (1 + 8 * zParam κ M τ) ≤ orderBase G ρ M :=
  mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left w.below.le (by norm_num)) _) (sq_nonneg _)

def costConstant (G ρ t H U c₀ : ℝ) :=
  t * U * ceilingCoeff G ρ * (U * t * ceilingCoeff G ρ + H^2 / c₀)

theorem fourthCost_le {m J : ℕ} (w : Region κ M τ t G ρ) (hU : 0 ≤ U) (hb : 0 ≤ b)
    (hc₀ : 0 < c₀) (hk : c₀ * τ ^ D ≤ κ)
    (h₁ : (1920:ℝ)^m / J ≤ (τ ^ E)^4)
    (h₂ : (1920:ℝ)^m * orderBase G ρ M ^ m * exp (-(b/τ)) ≤ τ ^ D * τ * (τ ^ E)^4) :
    fourthCost m J κ M τ b t H U ≤ costConstant G ρ t H U c₀ * (τ ^ E)^4 := by
  have hτ := w.pos
  have ht := w.horizon
  have hκ := w.lambda
  have hn := w.total_nn b m
  have hc := (w.coeff_upper hb m).trans w.unrestricted_ceiling
  have hz := w.zpos
  have hC := ceilingCoeff_pos G ρ
  have ha : 1920^m * (U * (t / J) * coefficient m κ M τ b) ≤
      U * t * ceilingCoeff G ρ * (τ ^ E)^4 := by
    rw [show (1920:ℝ)^m * (U * (t / J) * coefficient m κ M τ b) =
      U * t * coefficient m κ M τ b * (1920^m / J) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) h₁ (by positivity)
      (by positivity)
  have hf : fixedUpper κ M τ b H m ≤ H^2 * orderBase G ρ M ^ m * exp (-(b/τ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) w.orderBase_bound _) (sq_nonneg _)) (exp_pos _).le
  have h₃ : (1920:ℝ)^m * (fixedUpper κ M τ b H m / (κ * τ)) ≤
      H^2 / c₀ * (τ ^ E)^4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 1920^m * (H^2 * orderBase G ρ M ^ m * exp (-(b/τ))) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = H^2 * (1920^m * orderBase G ρ M ^ m * exp (-(b/τ))) := by ring
      _ ≤ H^2 * (τ ^ D * τ * (τ ^ E)^4) :=
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = H^2 / c₀ * (τ ^ E)^4 * (c₀ * τ ^ D * τ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hτ.le) (by positivity)
  have hF : 0 ≤ fixedUpper κ M τ b H m := by unfold fixedUpper; positivity
  rw [fourthCost,costConstant,mul_assoc (t * U * ceilingCoeff G ρ),add_mul,mul_add]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
    (add_le_add ha h₃) (by positivity) (by positivity)

namespace Mesh
variable (x : Mesh q A D E)

theorem base_power (hs : 1 ≤ ell τ) (hR : 1 ≤ R) :
    R ^ x.orders τ ≤ exp ((x.c+1)*log R * ell τ) := by
  have hp := zero_lt_one.trans_le hR
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (x.orders_le hs) (Real.log_nonneg hR)

theorem grid_cost (hτ : 0 < τ) (hs : 1 ≤ ell τ) :
    (1920:ℝ)^x.orders τ / x.cells τ ≤ (τ^E)^4 := by
  refine (div_le_div₀ (exp_pos _).le (x.base_power hs (show (1:ℝ) ≤ 1920 by norm_num))
    (exp_pos _) (x.cells_ge τ)).trans_eq ?_
  rw [← Real.exp_sub,Real.rpow_def_of_pos hτ,← Real.exp_nat_mul]
  congr 1
  unfold P ell
  push_cast
  ring

theorem fixed_cost (hτ : 0 < τ) (hs : 1 ≤ ell τ) :
    (1920:ℝ)^x.orders τ * A ^ x.orders τ * exp (-(x.margin τ / τ)) ≤
      τ^D * τ * (τ^E)^4 := by
  have hb := zero_lt_one.trans_le x.base
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (x.base_power hs (show (1:ℝ) ≤ 1920 by norm_num)) (x.base_power hs x.base)
    (by positivity) (by positivity)) (exp_pos _).le).trans ?_
  rw [x.margin_div hτ,← Real.exp_add,← Real.exp_add,Real.rpow_def_of_pos hτ,
    Real.rpow_def_of_pos hτ,← Real.exp_nat_mul]
  conv_rhs => arg 1; arg 2; rw [← exp_neg_ell hτ]
  rw [← Real.exp_add,← Real.exp_add,exp_le_exp]
  push_cast
  rw [show log τ = -ell τ by simp [ell]]
  unfold Q P
  linarith

theorem cost (x : Mesh q (orderBase G ρ M) D E) (w : Region κ M τ t G ρ) (hU : 0 ≤ U)
    (hs : 1 ≤ ell τ) (hc₀ : 0 < c₀) (hk : c₀ * τ^D ≤ κ) (H : ℝ) :
    fourthCost (x.orders τ) (x.cells τ) κ M τ (x.margin τ) t H U ≤
      costConstant G ρ t H U c₀ * (τ^E)^4 :=
  fourthCost_le w hU (x.margin_pos w.pos hs).le hc₀ hk (x.grid_cost w.pos hs)
    (x.fixed_cost w.pos hs)

end Mesh
end NonlinearEW.Positive
