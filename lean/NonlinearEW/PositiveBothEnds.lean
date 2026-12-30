import NonlinearEW.PositiveDisplacement

/-!
# Replacing the early end of a chain by its value at the latest vertex

The squared error disintegrates into exactly the same gap and size measure
as the flat problem, with the spatial integral bounded by a function of the
latest time and the total span.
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


def fullKernel (τ β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) : ℝ :=
  {p | descending (n+1) T (clockRow p)}.indicator
    (fun q => chi .free (n+1) τ (β*L) T (clockRow q) (sizeRow β q) *
      (a.g (q n).1 (q n).2.1 * a.testHeat (q 0).1 (q 0).2.1 * (innerProduct β L n q).toReal)) p

theorem fullKernel_meas (τ β L : ℝ) (n : ℕ) : Measurable (a.fullKernel τ β L n) := by
  unfold fullKernel
  refine Measurable.indicator ?_ (measurable_descending _ measurable_const measurable_clockRow)
  have := innerProduct_meas β L n
  fun_prop

def charge (n : ℕ) (τ M : ℝ) (u v : Row) :=
  ‖chi .free (n+1) τ M T u v‖ₑ ^ 2 * ENNReal.ofReal (a.toll (u 0) (u 0-u n))

@[fun_prop] theorem charge_meas {X : Type} [MeasurableSpace X] {u v : X → Row}
    (n : ℕ) (τ M : ℝ) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => a.charge n τ M (u x) (v x) := by
  unfold charge
  fun_prop

theorem fullKernel_error (h : Setup α β κ L b) (n : ℕ) :
    (∫⁻ p, ‖a.fullKernel (2-α) β L n p - freeKernel (2-α) β L T a.factor n p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) T) ≤
      dataMass n α κ (β*L) T (a.charge n (2-α) (β*L)) := by
  let F (u v : Row) (w : ℕ → Plane) := physical (n+1) v *
    ‖chi .free (n+1) (2-α) (β*L) T u v‖ₑ ^ 2 * a.spatialError n u w
  have hm : Measurable fun x : Row × Row × (ℕ → Plane) => F x.1 x.2.1 x.2.2 := by
    unfold F
    fun_prop
  have hf (p : Ordered.Path Plane) :
      ‖a.fullKernel (2-α) β L n p - freeKernel (2-α) β L T a.factor n p‖ₑ ^ 2 =
      band β 0 L (n+1) T p * F (clockRow p) (sizeRow β p) (placeRow p) := by
    by_cases hu : descending (n+1) T (clockRow p)
    · rw [fullKernel,freeKernel,weighted,band,indicator_of_mem hu,indicator_of_mem hu,
        indicator_of_mem hu,factor,← mul_sub,← sub_mul,← sub_mul,eNorm_mul,eNorm_mul,eNorm_mul,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (innerProduct_finite _ _ _ _),
        innerProduct,mul_pow,mul_pow,mul_pow,mul_pow,visitWeight_square]
      dsimp only [F,spatialError,clockRow,placeRow]
      ring
    · simp [fullKernel,freeKernel,weighted,band,hu]
  simp_rw [hf]
  rw [intensity,ordered_rows h.lower h.beta L _ _ volume (F := F) hm,h.coupling,dataMass]
  apply lintegral_mono_ae
  filter_upwards [times_ae (n+1) T] with u hu
  refine lintegral_mono fun v => ?_
  unfold F charge
  rw [lintegral_const_mul _ (by fun_prop)]
  exact (mul_le_mul_right (a.spatialError_le hu) _).trans_eq (by ring)

end Datum
end NonlinearEW.Positive
