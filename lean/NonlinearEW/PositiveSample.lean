import NonlinearEW.PositiveFamily

/-!
# The tested solution and its masked-chaos approximation

Both variables live on the original Poisson space, even when their
common time origin is strictly positive.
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


def field (N : Kernel Ω (Atom Plane)) (α β : ℝ) (x : Plane) :=
  Ordered.full N α β a.r (Ordered.shifted a.r a.profile.val) (a.t,x)

def X (N : Kernel Ω (Atom Plane)) (α β : ℝ) :=
  Ordered.test a.test (a.field N α β)

def Y (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) := (a.second w).value hN

omit [IsSFiniteKernel N] in
theorem field_eq (N : Kernel Ω (Atom Plane)) (α β : ℝ) (x : Plane) (ω : Ω) :
    a.field N α β x ω =
      a.profile.full (N.map (shiftClock α a.r).atom) α β (a.t-a.r,x) ω := by
  rw [← Ordered.full_profile]
  unfold field Ordered.full Ordered.upperStep Ordered.upper
  change _ = liminf (fun k =>
    (sol heat (weightTop β (invLevel k)) 0 a.profile.val (massTop α β (invLevel k))
      ((N.map (Ordered.clockShift Plane a.r)) ω) (a.t-a.r,x)).toReal) atTop
  simp only [Kernel.map_apply _ (Ordered.clockShift Plane a.r).measurable,
    Ordered.sol_clockShift _ _ a.r _ _ _ (a.t,x)]

omit [IsSFiniteKernel N] in
theorem X_eq (N : Kernel Ω (Atom Plane)) (α β : ℝ) :
    a.X N α β = Ordered.testFull (N.map (shiftClock α a.r).atom) α β (a.t-a.r)
      a.profile.val a.test := by
  funext ω
  unfold X Ordered.testFull Ordered.test
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (a.test x * ·)
    (a.field_eq N α β x ω))

theorem Y_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    a.Y hN w = w.spatial ((shiftClock α a.r).mecke hN) a.ends ENNReal.ofReal_ne_top := by
  funext ω
  rw [Y,Ordered.SecondSeries.value,← a.series_translate hN w,family,← a.local_mean (2-α) β L]
  rfl

theorem field_integrable (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    Integrable (uncurry fun x ω => a.test x * a.field N α β x ω) (volume.prod P) := by
  have hm : Measurable (uncurry (a.field N α β)) := by
    unfold uncurry
    simp_rw [a.field_eq]
    exact Ordered.full_slice a.profile.heatFlow.measurable
  refine Ordered.tested_product_integrable hm a.test_meas
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top a.mass) ENNReal.one_ne_top ?_
  intro x
  simp_rw [a.field_eq,mul_one]
  exact (a.profile.full_enorm (q:=(a.t-a.r,x)) ((shiftClock α a.r).mecke hN)
    ha ha' hβ a.duration.le).le

theorem X_int (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) : Integrable (a.X N α β) P :=
  (a.field_integrable hN ha ha' hβ).integral_prod_right

theorem X_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    (∫ ω, a.X N α β ω ∂P) = a.expected := by
  unfold X Ordered.test expected
  rw [← integral_integral_swap (a.field_integrable hN ha ha' hβ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [a.field_eq,integral_const_mul]
  rw [a.profile.full_mean ((shiftClock α a.r).mecke hN) ha ha' hβ
    (show 0 ≤ (a.t-a.r,x).1 from a.duration.le),a.profile_real _ a.duration]

theorem Y_mem (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) : MemLp (a.Y hN w) 2 P :=
  (a.second w).value_memLp hN

theorem Y_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    (∫ ω, a.Y hN w ω ∂P) = a.expected :=
  (a.second w).mean hN

theorem cost (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    (∫ ω, |a.X N α β ω - a.Y hN w ω| ∂P) ≤
      H*V * (testConstant T * κ * (2-α)^2) := by
  have ht := w.pos.trans_le w.horizon
  have hc := testConstant_pos ht
  have hk := w.lambda
  have hH := a.H_nn
  have hV := a.V_nn
  have hi := (a.X_int hN w.alpha w.upper w.coupling.le).sub
    ((a.Y_mem hN w).integrable (by norm_num))
  have he := ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)
  simp only [Pi.sub_apply] at he
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),he,ENNReal.ofReal_mul (mul_nonneg hH hV)]
  have h := (w.spatial_approx ((shiftClock α a.r).mecke hN) a.profile a.ends
    ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top a.mass)).2.2.2.1
  refine le_trans ?_ (h.trans (mul_le_mul' a.mass (ENNReal.ofReal_le_ofReal (approx_upper w))))
  rw [a.X_eq,a.Y_eq hN w]
  exact lintegral_mono fun ω => by rw [← ofReal_norm,Real.norm_eq_abs,abs_sub_comm]

end Datum
end NonlinearEW.Positive
