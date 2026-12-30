import NonlinearEW.PositiveCharge

/-!
# Summed energy cost for the approximation at the latest vertex
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}

variable {m J : ℕ}

theorem Setup.keptCharge_sum (h : Setup α β κ L b) (m : ℕ) (C : ℝ≥0∞) :
    (∑' n : ℕ, if n < m then C * ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) else 0) =
      C * ENNReal.ofReal (totalMass m κ (β*L) (2-α) b) := by
  rw [tsum_eq_sum (s := range m) (fun n hn => ite_eq_right (mt Finset.mem_range.mpr hn)),
    totalMass,ENNReal.ofReal_sum_of_nonneg (fun i _ => h.mass_nn i),Finset.mul_sum]
  exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)

def Mesh.travel (x : Mesh q A D E) (G ρ M T K H V : ℝ) :=
  x.precision G ρ M T K * (6*H*(H*(H*V))) + x.stripCost G ρ * (4*H*(H*(H*V)))

theorem Mesh.travel_nn (x : Mesh q A D E) (hK : 0 ≤ K) (ht : 0 ≤ T)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (G ρ M : ℝ) : 0 ≤ x.travel G ρ M T K H V := by
  have := x.precision_nn hK ht G ρ M
  have := x.c_pos
  have := ceilingCoeff_pos G ρ
  unfold travel stripCost
  positivity

theorem Tuned.width_cost (y : Tuned x G ρ M T K c₀ κ τ) :
    x.orders τ * fromLog τ 1 (x.margin τ) * totalMass (x.orders τ) κ M τ (x.margin τ) ≤
      x.stripCost G ρ * smallScale τ * (κ*τ) := by
  have hτ := y.region.pos
  have hk := y.region.lambda
  have hj : (1:ℝ) ≤ x.cells τ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h₀ := y.region.total_nn (x.margin τ) (x.orders τ)
  have hw := (mul_le_mul_of_nonneg_right (show ↑(x.orders τ) * fromLog τ 1 (x.margin τ) ≤ strips (x.orders τ) (x.cells τ) τ (x.margin τ) from
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (fromLog_pos zero_lt_one _ _).le) hj) h₀).trans
      (x.strip_bound y.region y.log)
  have hu := mul_le_mul_of_nonneg_right hw (mul_pos hk hτ).le
  rw [coefficient,mul_assoc (x.orders τ * fromLog τ 1 (x.margin τ)),
    div_mul_cancel₀ _ (mul_pos hk hτ).ne'] at hu
  exact hu

namespace Datum
variable (a : Datum T H V)

theorem fullKernel_sum (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (he : maskLoss m (2-α) b ≤ 1/2) (J : ℕ) [NeZero J] :
    (∑' n, ∫⁻ p, ‖a.fullKernel (2-α) β L n p - freeKernel (2-α) β L T a.factor n p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) T) ≤
      ENNReal.ofReal (loss m J κ (β*L) (2-α) T b * (κ*(2-α)) * (6*H*(H*(H*V))) +
        (4*H*(H*(H*V)) * (m * fromLog (2-α) 1 b)) * totalMass m κ (β*L) (2-α) b) := by
  have := a.H_nn
  have := a.V_nn
  have := h.tau
  have := w.lambda
  have hl := h.loss_bound w he J
  have := hl.1
  have := h.gap_width m
  have := h.totalMass_nn m
  refine (tsum_le_tsum (fun n => (a.fullKernel_error h n).trans
    (a.charge_mass h n m J))).trans ?_
  rw [tsum_add,ENNReal.tsum_mul_right,h.keptCharge_sum,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul' (show 0 ≤ 6*H*(H*(H*V)) by positivity),
    ENNReal.ofReal_mul' (h.totalMass_nn _)]
  exact add_le_add (mul_le_mul_left hl.2 _) le_rfl

theorem fullKernel_rate (h : Setup α β κ L (x.margin (2-α)))
    (y : Tuned x G ρ (β*L) T K c₀ κ (2-α)) :
    (∑' n, ∫⁻ p, ‖a.fullKernel (2-α) β L n p - freeKernel (2-α) β L T a.factor n p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) T) ≤
      ENNReal.ofReal (x.travel G ρ (β*L) T K H V * smallScale (2-α) * (κ*(2-α))) := by
  have := a.H_nn
  have := a.V_nn
  have hz := mul_pos y.region.lambda h.tau
  refine (a.fullKernel_sum h y.region y.mask (x.cells (2-α))).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold Mesh.travel
  rw [mul_right_comm _ (κ*(2-α)),mul_assoc (4*H*(H*(H*V)))]
  exact (add_le_add (mul_le_mul_of_nonneg_right (y.loss (show 0 ≤ 6*H*(H*(H*V)) by positivity)) hz.le)
    (mul_le_mul_of_nonneg_left y.width_cost (by positivity))).trans_eq (by ring)

end Datum
end NonlinearEW.Positive
