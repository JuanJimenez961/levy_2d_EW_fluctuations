import NonlinearEW.OrderedChange
import NonlinearEW.OrderedTime
import NonlinearEW.PositiveStrict
import StablePAM.Windows.ParabolicDilation

/-!
# Parabolic changes of scale for point blocks

Translate the time interval of length a ending at t to start at zero,
then dilate it to unit length. In two dimensions a jump contributes the
same heat-weighted amplitude in the new coordinates and the effective
parameter is multiplied by a^(2−α).
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]

def spaceScale (a : ℝ) := Real.sqrt a⁻¹
def jumpScale (α a : ℝ) := a⁻¹ ^ ((2:ℝ)/α)
def localCoupling (α β a : ℝ) := (a⁻¹ / jumpScale α a) * β
def localLambda (α κ a : ℝ) := κ * a ^ (2-α)

theorem spaceScale_pos (ha : 0 < a) : 0 < spaceScale a :=
  Real.sqrt_pos.mpr (inv_pos.mpr ha)

theorem spaceScale_square (ha : 0 < a) : spaceScale a ^ 2 = a⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr ha.le)

theorem jumpScale_pos (α : ℝ) (ha : 0 < a) : 0 < jumpScale α a :=
  Real.rpow_pos_of_pos (inv_pos.mpr ha) _

theorem jumpScale_pow (hα : 0 < α) (ha : 0 < a) :
    jumpScale α a ^ α = (a⁻¹)^2 := by
  rw [jumpScale,← Real.rpow_mul (inv_nonneg.mpr ha.le),div_mul_cancel₀ _ hα.ne',
    Real.rpow_two]

theorem localCoupling_pos (α : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    0 < localCoupling α β a :=
  mul_pos (div_pos (inv_pos.mpr ha) (jumpScale_pos α ha)) hβ

theorem localCoupling_mul (α β : ℝ) (ha : 0 < a) (z : ℝ) :
    localCoupling α β a * (jumpScale α a * z) = β * z / a := by
  have hj := jumpScale_pos α ha
  unfold localCoupling
  field_simp

theorem localLambda_pos (α : ℝ) (hk : 0 < κ) (ha : 0 < a) :
    0 < localLambda α κ a := mul_pos hk (Real.rpow_pos_of_pos ha _)

theorem localCoupling_scale (hα : 0 < α) (hβ : 0 < β)
    (he : α * β ^ α = κ * (2-α)^2) (ha : 0 < a) :
    α * localCoupling α β a ^ α = localLambda α κ a * (2-α)^2 := by
  have hj := jumpScale_pos α ha
  rw [localCoupling,Real.mul_rpow (by positivity) hβ.le,
    Real.div_rpow (by positivity) hj.le,jumpScale_pow hα ha,
    Real.inv_rpow ha.le,inv_pow,localLambda,Real.rpow_sub ha,Real.rpow_two]
  calc
    _ = (α * β ^ α) * (a^2 / a^α) := by rw [div_inv_eq_mul]; ring
    _ = _ := by rw [he]; ring

def zoom (hα : 0 < α) (ha : 0 < a) (t : ℝ) : ClockMap (intensity 2 α) where
  atom := (clockShift Plane (t-a)).trans
    (parabolicAtom 2 (spaceScale_pos ha) (jumpScale_pos α ha))
  clock r := (r - (t-a)) / a
  mono := fun _ _ hr => div_lt_div_of_pos_right (sub_lt_sub_right hr _) ha
  time z := by
    change spaceScale a ^ 2 * (clockShift Plane (t-a) z).1 = _
    rw [spaceScale_square ha,clockShift_apply]
    simp only [div_eq_mul_inv,mul_comm]
  invariant := by
    rw [MeasurableEquiv.coe_trans,← Measure.map_map
      (parabolicAtom 2 (spaceScale_pos ha) (jumpScale_pos α ha)).measurable
      (clockShift Plane (t-a)).measurable]
    change (((volume : Measure ℝ).prod ((volume : Measure Plane).prod (levyMeasure α))).map
      (clockShift Plane (t-a))).map _ = _
    rw [clockShift_invariant]
    exact intensity_map_parabolicAtom hα.le _ _ (by
      rw [jumpScale_pow hα ha,show 2+2=2*2 by decide,pow_mul,spaceScale_square ha])

theorem zoom_clock (hα : 0 < α) (ha : 0 < a) (t s : ℝ) :
    (zoom hα ha t).clock s = (s - (t-a)) / a := rfl

@[simp] theorem zoom_end (hα : 0 < α) (ha : 0 < a) (t : ℝ) :
    (zoom hα ha t).clock t = 1 := by
  rw [zoom_clock,sub_sub_cancel,div_self ha.ne']

theorem zoom_atom (hα : 0 < α) (ha : 0 < a) (t : ℝ) (z : Atom Plane) :
    (zoom hα ha t).atom z =
      ((z.1-(t-a))/a,spaceScale a • z.2.1,jumpScale α a * z.2.2) :=
  Prod.ext ((zoom hα ha t).time z) rfl

theorem zoom_heat (ha : 0 < a) (x y : Plane) (s : ℝ) :
    heat (s/a) (spaceScale a • x) (spaceScale a • y) = ENNReal.ofReal a * heat s x y := by
  simpa only [spaceScale_square ha,inv_inv,div_eq_inv_mul] using
    heat_parabolic (spaceScale_pos ha) s x y

end NonlinearEW.Ordered
