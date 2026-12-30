import NonlinearEW.PositiveTimeToll

/-!
# Distribution of the displacement under the squared heat chain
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


theorem half_chain (hu : descending (n+1) t u) (x : Plane)
    {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, traceRow halfHeat (fun _ => 1) (n+1) (t,x) u w * F (w n)
      ∂rowLaw volume (n+1)) = ∫⁻ z, halfHeat (t-u n) x z * F z := by
  have hm (k : ℕ) (t : ℝ) (u : Row) (y : Plane) :
      Measurable (traceRow halfHeat (fun _ => 1) k (t,y) u) :=
    measurable_traceRow halfHeat_transition.measurable measurable_const k
      measurable_const measurable_const measurable_id
  induction n generalizing u t x with
  | zero =>
    rw [row_step _ (by exact (hm _ _ _ _).mul (hF.comp (measurable_pi_apply _)))]
    simp [traceRow,rowLaw]
  | succ n ih =>
    rw [row_step _ (by exact (hm _ _ _ _).mul (hF.comp (measurable_pi_apply _)))]
    have he (y : Plane) :
        (∫⁻ w, traceRow halfHeat (fun _ => 1) (n+2) (t,x) u (push y w) * F (push y w (n+1))
            ∂rowLaw volume (n+1)) =
          ∫⁻ z, halfHeat (t-u 0) x y * halfHeat (u 0-u (n+1)) y z * F z := by
      have h₁ := ih hu.2 y
      have h₂ : ∀ w, traceRow halfHeat (fun _ => 1) (n+2) (t,x) u (push y w) * F (push y w (n+1)) =
          halfHeat (t-u 0) x y *
            (traceRow halfHeat (fun _ => 1) (n+1) (u 0,y) (rest u) w * F (w n)) := by
        intro w
        rw [traceRow,push_zero,rest_push,mul_assoc,mul_left_comm]
        rfl
      simp_rw [h₂]
      rw [lintegral_const_mul _ (by exact (hm _ _ _ _).mul (hF.comp (measurable_pi_apply _))),h₁,
        ← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun z => (mul_assoc ..).symm
    simp_rw [he]
    rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; fun_prop)]
    have h₁ : 0 < u 0-u (n+1) :=
      sub_pos.mpr (descending_inside hu.2 n (Nat.lt_succ_self _)).2
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const _ (by fun_prop),
      halfHeat_transition.chapman_kolmogorov _ _ x y (sub_pos.mpr hu.1.2) h₁,sub_add_sub_cancel]

namespace Datum
variable (a : Datum T H V)

def spatialError (n : ℕ) (u : Row) (w : ℕ → Plane) :=
  ‖a.testHeat (u 0) (w 0)‖ₑ ^ 2 *
    (innerHeat n u w ^ 2 * ‖a.g (u n) (w n) - a.g (u 0) (w 0)‖ₑ ^ 2)

@[fun_prop] theorem spatialError_meas {X : Type} [MeasurableSpace X] {u : X → Row}
    {w : X → ℕ → Plane} (n : ℕ) (hu : Measurable u) (hw : Measurable w) :
    Measurable fun y => a.spatialError n (u y) (w y) := by
  unfold spatialError
  fun_prop

theorem spatialError_eq (hu : descending (n+2) T u) :
    (∫⁻ w, a.spatialError (n+1) u w ∂rowLaw volume (n+2)) =
      shape .free (n+2) T u * a.displacement (u 0) (u 0-u (n+1)) := by
  let F (x y : Plane) := ‖a.g (u (n+1)) y - a.g (u 0) x‖ₑ ^ 2
  have hF (x : Plane) : Measurable (F x) := by unfold F; fun_prop
  have hrow (x : Plane) :
      (∫⁻ w, a.spatialError (n+1) u (push x w) ∂rowLaw volume (n+1)) =
        shape .free (n+2) T u * (‖a.testHeat (u 0) x‖ₑ ^ 2 *
          ∫⁻ z, halfHeat (u 0-u (n+1)) x z * F x z) := by
    have he (w : ℕ → Plane) :
        a.spatialError (n+1) u (push x w) =
          shape .free (n+2) T u * (‖a.testHeat (u 0) x‖ₑ ^ 2 *
            (traceRow halfHeat (fun _ => 1) (n+1) (u 0,x) (rest u) w * F x (w n))) := by
      rw [spatialError,innerHeat,shape_free_step,push_zero,rest_push,
        traceRow_square (fun _ => 1) (q:=(u 0,x)) hu.2]
      simp only [one_pow]
      rw [mul_assoc (shape ..),mul_left_comm]
      rfl
    have hm : Measurable fun w : ℕ → Plane =>
        traceRow halfHeat (fun _ => 1) (n+1) (u 0,x) (rest u) w * F x (w n) :=
      (measurable_traceRow halfHeat_transition.measurable measurable_const _
        measurable_const measurable_const measurable_id).mul ((hF x).comp (measurable_pi_apply _))
    simp_rw [he]
    rw [lintegral_const_mul _ (by exact measurable_const.mul hm),lintegral_const_mul _ hm,
      half_chain hu.2 x (hF x)]
    rfl
  rw [row_step _ (by fun_prop)]
  simp_rw [hrow]
  rw [lintegral_const_mul _ (by unfold F; fun_prop),displacement,sub_sub_cancel]

theorem spatialError_le (hu : descending (n+1) T u) :
    (∫⁻ w, a.spatialError n u w ∂rowLaw volume (n+1)) ≤
      shape .free (n+1) T u * ENNReal.ofReal (a.toll (u 0) (u 0-u n)) := by
  cases n with
  | zero => simp [spatialError]
  | succ n =>
    rw [a.spatialError_eq hu]
    have h : 0 < u 0-u (n+1) := sub_pos.mpr (descending_inside hu.2 n (Nat.lt_succ_self _)).2
    exact mul_le_mul_right (a.displacement_toll h _) _

end Datum
end NonlinearEW.Positive
