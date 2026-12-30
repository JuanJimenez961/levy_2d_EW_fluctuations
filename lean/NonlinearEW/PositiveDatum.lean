import NonlinearEW.PositiveSchedule
import NonlinearEW.PastHeat
import NonlinearEW.OrderedTime

/-!
# Spatial observations with two bounded end functions

The observation may start after time zero. Either end is allowed to
supply the integrable factor. The first stage treats a nonnegative
initial function and a signed test.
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


/-- Uniform first absolute moment of a spatial function. -/
def FiniteEnd (φ : Plane → ℝ) (V : ℝ) : Prop :=
  Integrable φ ∧ (∫ y, ‖φ y‖) ≤ V

structure Input (T H V : ℝ) where
  r : ℝ
  t : ℝ
  left : 0 ≤ r
  order : r < t
  right : t ≤ T
  initial : Plane → ℝ
  test : Plane → ℝ
  initial_meas : Measurable initial
  test_meas : Measurable test
  initial_bound : ∀ x, ‖initial x‖ ≤ H
  test_bound : ∀ x, ‖test x‖ ≤ H
  finite : FiniteEnd initial V ∨ FiniteEnd test V

structure Datum (T H V : ℝ) extends Input T H V where
  nonneg : ∀ x, 0 ≤ initial x

theorem FiniteEnd.nn (h : FiniteEnd φ V) : 0 ≤ V :=
  (integral_nonneg fun _ => norm_nonneg _).trans h.2

theorem FiniteEnd.norm (h : FiniteEnd φ V) : FiniteEnd (fun x => ‖φ x‖) V :=
  ⟨h.1.norm,by simpa using h.2⟩

theorem FiniteEnd.zero (hV : 0 ≤ V) : FiniteEnd (fun _ => 0) V :=
  ⟨integrable_zero ..,by simpa using hV⟩

theorem FiniteEnd.evolve (h : FiniteEnd φ V) (hm : Measurable φ) (hs : 0 < s) :
    FiniteEnd (NonlinearEW.evolve φ s) V :=
  ⟨(evolve_contraction hm h.1 hs).1,(evolve_contraction hm h.1 hs).2.trans h.2⟩

theorem FiniteEnd.mul (h : FiniteEnd φ V) (hH : 0 ≤ H) (hm : Measurable ψ)
    (hb : ∀ x, ‖ψ x‖ ≤ H) : FiniteEnd (fun x => φ x * ψ x) (H*V) := by
  have hi := h.1.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hi,(integral_mono hi.norm (h.1.norm.const_mul H) ?_).trans ?_⟩
  · exact fun x => by rw [norm_mul,mul_comm H]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2 hH

theorem FiniteEnd.mul_left (h : FiniteEnd φ V) (hH : 0 ≤ H) (hm : Measurable ψ)
    (hb : ∀ x, ‖ψ x‖ ≤ H) : FiniteEnd (fun x => ψ x * φ x) (H*V) := by
  simp_rw [mul_comm (ψ _) (φ _)]
  exact h.mul hH hm hb

theorem FiniteEnd.enorm (h : FiniteEnd φ V) :
    (∫⁻ x, ‖φ x‖ₑ) ≤ ENNReal.ofReal V := by
  have he := ofReal_integral_eq_lintegral_ofReal h.1.norm (ae_of_all _ fun _ => norm_nonneg _)
  simp only [ofReal_norm] at he
  exact he.symm.le.trans (ENNReal.ofReal_le_ofReal h.2)

theorem FiniteEnd.cap (h : FiniteEnd φ V) (hm : Measurable ψ) (hb : ∀ x, ‖ψ x‖ ≤ ‖φ x‖) :
    FiniteEnd ψ V := by
  have hi := h.1.mono hm.aestronglyMeasurable (ae_of_all _ hb)
  exact ⟨hi,(integral_mono hi.norm h.1.norm hb).trans h.2⟩

namespace Datum
variable (a : Datum T H V)

theorem pos : 0 < a.t := a.left.trans_lt a.order
theorem duration : 0 < a.t - a.r := sub_pos.mpr a.order
theorem within : a.t - a.r ≤ T := (sub_le_self _ a.left).trans a.right
include a in
theorem H_nn : 0 ≤ H := (norm_nonneg _).trans (a.initial_bound 0)
include a in
theorem V_nn : 0 ≤ V := a.finite.elim FiniteEnd.nn FiniteEnd.nn

theorem init_le (x : Plane) : a.initial x ≤ H :=
  (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using a.initial_bound x)

def profile : Profile := Profile.fromInitial a.initial a.initial_meas a.H_nn a.init_le

theorem profile_real (s : ℝ) (hs : 0 < s) (x : Plane) :
    a.profile.real (s,x) = evolve a.initial s x :=
  Profile.fromInitial_real _ a.initial_meas a.H_nn a.init_le a.nonneg (s,x) hs

theorem profile_eq (s : ℝ) (hs : 0 < s) (x : Plane) :
    a.profile.val (s,x) = ENNReal.ofReal (evolve a.initial s x) := by
  rw [← a.profile_real s hs,Profile.real,ENNReal.ofReal_toReal (a.profile.finite _ hs.le)]

/-- The heat evolution of the initial datum at absolute time `s`. -/
def g (s : ℝ) (x : Plane) := if a.r < s then evolve a.initial (s-a.r) x else 0

/-- The terminal heat average and its nonnegative envelope. -/
def testHeat (s : ℝ) (x : Plane) := if s < a.t then evolve a.test (a.t-s) x else 0
def envelope (s : ℝ) (x : Plane) :=
  if s < a.t then evolve (fun y => ‖a.test y‖) (a.t-s) x else 0

def factor (q : ℝ × Plane) := a.g q.1 q.2 * a.testHeat q.1 q.2

@[fun_prop] theorem g_meas {X : Type} [MeasurableSpace X] {s : X → ℝ} {x : X → Plane}
    (hs : Measurable s) (hx : Measurable x) : Measurable fun y => a.g (s y) (x y) :=
  Measurable.ite (measurableSet_lt measurable_const hs)
    ((measurable_evolve a.initial_meas).comp ((hs.sub_const _).prodMk hx)) measurable_const

@[fun_prop] theorem testHeat_meas {X : Type} [MeasurableSpace X] {s : X → ℝ} {x : X → Plane}
    (hs : Measurable s) (hx : Measurable x) : Measurable fun y => a.testHeat (s y) (x y) :=
  Measurable.ite (measurableSet_lt hs measurable_const)
    ((measurable_evolve a.test_meas).comp ((hs.const_sub _).prodMk hx)) measurable_const

@[fun_prop] theorem envelope_meas {X : Type} [MeasurableSpace X] {s : X → ℝ} {x : X → Plane}
    (hs : Measurable s) (hx : Measurable x) : Measurable fun y => a.envelope (s y) (x y) :=
  Measurable.ite (measurableSet_lt hs measurable_const)
    ((measurable_evolve a.test_meas.norm).comp ((hs.const_sub _).prodMk hx)) measurable_const

@[fun_prop] theorem factor_meas : Measurable a.factor := by unfold factor; fun_prop

theorem g_nn (s : ℝ) (x : Plane) : 0 ≤ a.g s x := by
  rw [g]
  split_ifs
  · exact evolve_nn a.nonneg _ _
  · exact le_rfl

theorem envelope_nn (s : ℝ) (x : Plane) : 0 ≤ a.envelope s x := by
  rw [envelope]
  split_ifs
  · exact evolve_nn (fun _ => norm_nonneg _) _ _
  · exact le_rfl

theorem g_bound (s : ℝ) (x : Plane) : ‖a.g s x‖ ≤ H := by
  rw [g]
  split_ifs with hs
  · exact evolve_bound a.initial_meas a.initial_bound (sub_pos.mpr hs) _
  · simpa using a.H_nn

theorem test_bound_abs (y : Plane) : ‖‖a.test y‖‖ ≤ H := by
  simpa using a.test_bound y

theorem envelope_bound (s : ℝ) (x : Plane) : ‖a.envelope s x‖ ≤ H := by
  rw [envelope]
  split_ifs with hs
  · exact evolve_bound a.test_meas.norm a.test_bound_abs (sub_pos.mpr hs) _
  · simpa using a.H_nn

theorem test_le (s : ℝ) (x : Plane) : ‖a.testHeat s x‖ ≤ a.envelope s x := by
  rw [testHeat,envelope]
  split_ifs
  · unfold evolve
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_mul,Real.norm_of_nonneg (density_nn _ _ _)]
  · simp

theorem testHeat_bound (s : ℝ) (x : Plane) : ‖a.testHeat s x‖ ≤ H :=
  (a.test_le s x).trans ((le_abs_self _).trans (a.envelope_bound _ _))

end Datum
end NonlinearEW.Positive
