import NonlinearEW.PositiveDatum

/-!
# Mixed spatial bounds and a time-dependent energy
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


theorem g_finite (h : FiniteEnd a.initial V) (s : ℝ) : FiniteEnd (a.g s) V := by
  unfold g
  by_cases hs : a.r < s
  · simp only [hs,ite_true]
    exact h.evolve a.initial_meas (sub_pos.mpr hs)
  · simp only [hs,ite_false]
    exact .zero a.V_nn

theorem envelope_finite (h : FiniteEnd a.test V) (s : ℝ) :
    FiniteEnd (a.envelope s) V := by
  unfold envelope
  by_cases hs : s < a.t
  · simp only [hs,ite_true]
    exact h.norm.evolve a.test_meas.norm (sub_pos.mpr hs)
  · simp only [hs,ite_false]
    exact .zero a.V_nn

theorem testHeat_finite (h : FiniteEnd a.test V) (s : ℝ) :
    FiniteEnd (a.testHeat s) V :=
  (a.envelope_finite h s).cap (by fun_prop) fun x =>
    (a.test_le s x).trans (le_abs_self _)

theorem factor_finite (s : ℝ) : FiniteEnd (fun y => a.factor (s,y)) (H*V) := by
  rcases a.finite with h|h
  · exact (a.g_finite h s).mul a.H_nn (by fun_prop) (a.testHeat_bound s)
  · exact (a.testHeat_finite h s).mul_left a.H_nn (by fun_prop) (a.g_bound s)

theorem factor_eq_zero (q : ℝ × Plane) (hq : q.1 ∉ Set.Ioo a.r a.t) :
    a.factor q = 0 := by
  by_cases h : a.r < q.1
  · have hh : ¬ q.1 < a.t := fun h' => hq ⟨h,h'⟩
    simp [factor,testHeat,hh]
  · simp [factor,g,h]

theorem endpoint : Endpoint T a.factor (H^2) (H*V) := by
  refine ⟨a.factor_meas,fun q hq => a.factor_eq_zero q fun h =>
    hq (Set.Ioo_subset_Ioo a.left a.right h),?_,fun s => (a.factor_finite s).1,
    fun s => (a.factor_finite s).2⟩
  intro q
  rw [factor,norm_mul,sq]
  exact mul_le_mul (a.g_bound ..) (a.testHeat_bound ..) (norm_nonneg _) a.H_nn

theorem g_forward (hs : a.r < s-d) (hd : 0 < d) (x : Plane) :
    evolve (a.g (s-d)) d x = a.g s x := by
  have hs' : a.r < s := hs.trans (sub_lt_self s hd)
  unfold g
  simp only [hs,hs',ite_true]
  rw [evolve_add a.initial_meas a.nonneg a.initial_bound hd (sub_pos.mpr hs)]
  rw [show d+(s-d-a.r) = s-a.r by ring]

theorem envelope_backward (hs : s < a.t) (hd : 0 < d) (x : Plane) :
    evolve (a.envelope s) d x = a.envelope (s-d) x := by
  have hs' : s-d < a.t := (sub_lt_self s hd).trans hs
  unfold envelope
  simp only [hs,hs',ite_true]
  rw [evolve_add a.test_meas.norm (fun _ => norm_nonneg _) a.test_bound_abs hd
    (sub_pos.mpr hs)]
  rw [show d+(a.t-s) = a.t-(s-d) by ring]

/-- The nonnegative quantity used to measure variation across a heat chain. -/
def Q (s : ℝ) := ∫ x, a.envelope s x * a.g s x ^ 2

theorem Q_finite (s : ℝ) : FiniteEnd (fun x => a.envelope s x * a.g s x ^ 2) (H*(H*V)) := by
  have h : FiniteEnd (fun x => a.envelope s x * a.g s x) (H*V) := by
    rcases a.finite with h|h
    · exact (a.g_finite h s).mul_left a.H_nn (by fun_prop) (a.envelope_bound s)
    · exact (a.envelope_finite h s).mul a.H_nn (by fun_prop) (a.g_bound s)
  simp_rw [sq,← mul_assoc (a.envelope _ _)]
  exact h.mul a.H_nn (by fun_prop) (a.g_bound s)

@[fun_prop] theorem Q_meas : Measurable a.Q := by
  have hm : Measurable fun q : ℝ × Plane => a.envelope q.1 q.2 * a.g q.1 q.2 ^ 2 := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem Q_nn (s : ℝ) : 0 ≤ a.Q s :=
  integral_nonneg fun x => mul_nonneg (a.envelope_nn s x) (sq_nonneg _)

theorem Q_le (s : ℝ) : a.Q s ≤ H*(H*V) :=
  (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (a.Q_finite s).2)

theorem Q_zero (hs : s ∉ Set.Ioo a.r a.t) : a.Q s = 0 := by
  by_cases h : a.r < s
  · have h' : ¬s < a.t := fun h' => hs ⟨h,h'⟩
    simp [Q,envelope,h']
  · simp [Q,g,h]

theorem Q_bound (s : ℝ) : ‖a.Q s‖ ≤ H*(H*V) := by
  rw [Real.norm_of_nonneg (a.Q_nn _)]
  exact a.Q_le _

theorem Q_integrable : Integrable a.Q := by
  have hi : IntegrableOn a.Q (Set.Ioo a.r a.t) := Integrable.mono'
    (integrableOn_const (show volume (Set.Ioo a.r a.t) ≠ ∞ by simp))
    a.Q_meas.aestronglyMeasurable (ae_of_all _ a.Q_bound)
  have he : (Set.Ioo a.r a.t).indicator a.Q = a.Q := Set.indicator_eq_self.mpr
    fun _ h => by_contra fun ht => h (a.Q_zero ht)
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hi

end Datum
end NonlinearEW.Positive
