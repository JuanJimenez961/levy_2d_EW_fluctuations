import NonlinearEW.PositiveHeatVariance

/-!
# Energy transfer through the inner heat step

The nonnegative terminal profile is transported backwards while the
initial profile is transported forwards.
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

namespace Datum
variable (a : Datum T H V)


theorem Q_real (s : ℝ) :
    ENNReal.ofReal (a.Q s) =
      ∫⁻ x, ENNReal.ofReal (a.envelope s x) * ENNReal.ofReal (a.g s x ^ 2) := by
  rw [Q,ofReal_integral_eq_lintegral_ofReal (a.Q_finite s).1
    (ae_of_all _ fun x => mul_nonneg (a.envelope_nn _ _) (sq_nonneg _))]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (a.envelope_nn _ _)

def stepVar (s d : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (a.envelope s x) *
    ∫⁻ z, heat d x z * ‖a.g (s-d) z - a.g s x‖ₑ ^ 2

theorem duality (ht : s < a.t) (hd : 0 < d) :
    (∫⁻ x, ENNReal.ofReal (a.envelope s x) *
      ∫⁻ z, heat d x z * ENNReal.ofReal (a.g (s-d) z ^ 2)) = ENNReal.ofReal (a.Q (s-d)) := by
  rw [a.Q_real]
  have he (z : Plane) : ENNReal.ofReal (a.envelope (s-d) z) =
      ∫⁻ x, heat d z x * ENNReal.ofReal (a.envelope s x) := by
    rw [← a.envelope_backward ht hd,ofReal_evolve (by fun_prop)
      (a.envelope_nn s) (a.envelope_bound s) hd]
  simp_rw [he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; fun_prop)]
  refine lintegral_congr fun z => lintegral_congr fun x => ?_
  rw [planar_symm d x z]
  ring

theorem stepVar_eq (hs : a.r < s-d) (ht : s < a.t) (hd : 0 < d) :
    a.stepVar s d + ENNReal.ofReal (a.Q s) = ENNReal.ofReal (a.Q (s-d)) := by
  rw [stepVar,a.Q_real,← a.duality ht hd,
    ← lintegral_add_right _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← mul_add]
  have he := heat_centered hd (φ := a.g (s-d)) (by fun_prop) (a.g_bound _) x
  rw [a.g_forward hs hd] at he
  rw [he]

theorem Q_step (hs : a.r < s-d) (ht : s < a.t) (hd : 0 < d) :
    a.Q s ≤ a.Q (s-d) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (a.Q_nn _),← a.stepVar_eq hs ht hd]
  exact le_add_self

theorem stepVar_real (hs : a.r < s-d) (ht : s < a.t) (hd : 0 < d) :
    a.stepVar s d = ENNReal.ofReal (a.Q (s-d) - a.Q s) := by
  apply (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp
  rw [a.stepVar_eq hs ht hd,← ENNReal.ofReal_add (sub_nonneg.mpr (a.Q_step hs ht hd))
    (a.Q_nn _),sub_add_cancel]

theorem testHeat_sq (s : ℝ) (x : Plane) :
    ‖a.testHeat s x‖ₑ ^ 2 ≤ ENNReal.ofReal H * ENNReal.ofReal (a.envelope s x) := by
  rw [← ofReal_norm,sq]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (a.testHeat_bound _ _))
    (ENNReal.ofReal_le_ofReal (a.test_le _ _))

def displacement (s d : ℝ) :=
  ∫⁻ x, ‖a.testHeat s x‖ₑ ^ 2 *
    ∫⁻ z, halfHeat d x z * ‖a.g (s-d) z - a.g s x‖ₑ ^ 2

theorem displacement_le (hd : 0 < d) (s : ℝ) :
    a.displacement s d ≤ 2 * ENNReal.ofReal H * a.stepVar s d := by
  rw [displacement,stepVar,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun x => ?_
  have hi : (∫⁻ z, halfHeat d x z * ‖a.g (s-d) z - a.g s x‖ₑ ^ 2) ≤
      2 * (∫⁻ z, heat d x z * ‖a.g (s-d) z - a.g s x‖ₑ ^ 2) := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    exact lintegral_mono fun z => by
      rw [← mul_assoc]
      exact mul_le_mul_left (heat_two hd x z) _
  exact (mul_le_mul' (a.testHeat_sq s x) hi).trans_eq (by ring)

end Datum
end NonlinearEW.Positive
