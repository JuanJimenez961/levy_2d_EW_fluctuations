import NonlinearEW.PositivePrecision

/-!
# Accuracy estimates for a quantitative mesh
-/
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW.Positive
variable {κ M τ t G ρ b R z q K H U A D E c₀ : ℝ} {m J : ℕ}


structure Tuned (x : Mesh q A D E) (G ρ M t K c₀ κ τ : ℝ) : Prop where
  region : Region κ M τ t G ρ
  tail : Tail (buffer G ρ) q K
  base : A = orderBase G ρ M
  lower : 0 < c₀
  power : c₀ * τ^D ≤ κ
  log : 1 ≤ ell τ
  mask : maskLoss (x.orders τ) τ (x.margin τ) ≤ 1/2

def costFactor (G ρ t H U c₀ : ℝ) := |costConstant G ρ t H U c₀| + 1

theorem costFactor_one (G ρ t H U c₀ : ℝ) : 1 ≤ costFactor G ρ t H U c₀ :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem costFactor_pos (G ρ t H U c₀ : ℝ) : 0 < costFactor G ρ t H U c₀ :=
  zero_lt_one.trans_le (costFactor_one ..)

theorem costFactor_ge (G ρ t H U c₀ : ℝ) : costConstant G ρ t H U c₀ ≤
    costFactor G ρ t H U c₀ ^ 4 := by
  have h : costConstant G ρ t H U c₀ ≤ costFactor G ρ t H U c₀ :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact h.trans (le_self_pow₀ (costFactor_one ..) (by norm_num))

def Mesh.dev (x : Mesh q A D E) (G ρ M t K U : ℝ) :=
  Real.sqrt (x.precision G ρ M t K * U) + 1

theorem Mesh.dev_pos (x : Mesh q A D E) (G ρ M t K U : ℝ) :
    0 < x.dev G ρ M t K U := by unfold dev; positivity

namespace Tuned
variable {x : Mesh q A D E} (y : Tuned x G ρ M t K c₀ κ τ)
include y

theorem margin : 0 < x.margin τ := x.margin_pos y.region.pos y.log

theorem step : 0 < smallScale τ := smallScale_pos y.region.pos y.log

theorem upper : coefficient (x.orders τ) κ M τ (x.margin τ) ≤ ceilingCoeff G ρ :=
  (y.region.coeff_upper y.margin.le _).trans y.region.unrestricted_ceiling

theorem loss (hU : 0 ≤ U) :
    Positive.loss (x.orders τ) (x.cells τ) κ M τ t (x.margin τ) * U ≤
      x.precision G ρ M t K * smallScale τ * U :=
  mul_le_mul_of_nonneg_right (x.loss_bound y.region y.tail y.log) hU

theorem dev_sq (hU : 0 ≤ U) :
    x.precision G ρ M t K * smallScale τ * U ≤
      (x.dev G ρ M t K U * Real.sqrt (smallScale τ))^2 := by
  rw [mul_pow,Real.sq_sqrt y.step.le,mul_right_comm]
  have hp := x.precision_nn y.tail.constant.le y.region.horizon.le G ρ M
  refine mul_le_mul_of_nonneg_right ?_ y.step.le
  have h := Real.sq_sqrt (mul_nonneg hp hU)
  unfold Mesh.dev
  nlinarith [Real.sqrt_nonneg (x.precision G ρ M t K * U)]

theorem fourthCost (hU : 0 ≤ U) (H : ℝ) :
    Positive.fourthCost (x.orders τ) (x.cells τ) κ M τ (x.margin τ) t H U ≤
      (costFactor G ρ t H U c₀ * τ^E)^4 := by
  have he := y.base
  subst A
  rw [mul_pow]
  exact (x.cost y.region hU y.log y.lower y.power H).trans
    (mul_le_mul_of_nonneg_right (costFactor_ge ..) (by positivity))

theorem fourthCost_uniform (hU : 0 ≤ U) (H : ℝ) :
    Positive.fourthCost (x.orders τ) (x.cells τ) κ M τ (x.margin τ) t H U ≤
      costFactor G ρ t H U c₀ ^ 4 := by
  have hs := Real.rpow_le_one y.region.pos.le
    (y.region.small.trans (by norm_num : (1:ℝ)/2 ≤ 1)) x.e.le
  have hp := costFactor_pos G ρ t H U c₀
  refine (y.fourthCost hU H).trans (pow_le_pow_left₀
    (mul_nonneg hp.le (Real.rpow_nonneg y.region.pos.le _)) ?_ _)
  exact mul_le_of_le_one_right hp.le hs

end Tuned
end NonlinearEW.Positive
