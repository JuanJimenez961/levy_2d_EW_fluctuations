import NonlinearEW.PositiveSampleRate

/-!
# Signed data with an integrability assumption at either end

A signed initial function is treated by the linear extension of the
nonnegative solution. The field is tested only after subtracting the
positive and negative components on the same noise space.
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


namespace Input
variable (a : Input T H V)

def part (j : Bool) (x : Plane) :=
  if j then max (a.initial x) 0 else max (-a.initial x) 0

theorem part_meas (j : Bool) : Measurable (a.part j) := by
  cases j
  · exact a.initial_meas.neg.max measurable_const
  · exact a.initial_meas.max measurable_const

theorem part_nn (j : Bool) (x : Plane) : 0 ≤ a.part j x := by
  cases j <;> exact le_max_right _ _

theorem part_le (j : Bool) (x : Plane) : ‖a.part j x‖ ≤ ‖a.initial x‖ := by
  rw [Real.norm_of_nonneg (a.part_nn ..),Real.norm_eq_abs]
  cases j
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  · exact max_le (le_abs_self _) (abs_nonneg _)

def component (j : Bool) : Datum T H V where
  toInput := {a with
    initial := a.part j
    initial_meas := a.part_meas j
    initial_bound := fun x => (a.part_le j x).trans (a.initial_bound x)
    finite := a.finite.imp_left (fun h => h.cap (a.part_meas j) (a.part_le j))}
  nonneg := a.part_nn j

theorem initial_split (x : Plane) : a.initial x =
    (a.component true).initial x - (a.component false).initial x := by
  change _ = max (a.initial x) 0 - max (-a.initial x) 0
  rcases le_total (a.initial x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem evolve_split (hs : 0 < s) (x : Plane) : evolve a.initial s x =
    evolve (a.component true).initial s x - evolve (a.component false).initial s x := by
  have hi (j : Bool) :=
    (int_density hs x).mul_bdd (a.component j).initial_meas.aestronglyMeasurable
      (ae_of_all _ (a.component j).initial_bound)
  unfold evolve
  rw [← integral_sub (hi _) (hi _)]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [a.initial_split y,mul_sub])

def factor (q : ℝ × Plane) :=
  if q.1 ∈ Set.Ioo a.r a.t then
    evolve a.initial (q.1-a.r) q.2 * evolve a.test (a.t-q.1) q.2 else 0

theorem factor_split (q : ℝ × Plane) : a.factor q =
    (a.component true).factor q - (a.component false).factor q := by
  by_cases h : q.1 ∈ Set.Ioo a.r a.t
  · rw [factor,ite_eq_left h,a.evolve_split (sub_pos.mpr h.1),sub_mul,Datum.factor,
      Datum.factor,Datum.g,Datum.g,Datum.testHeat,Datum.testHeat]
    simp only [component,h.1,h.2,ite_true]
  · rw [factor,ite_eq_right h,(a.component true).factor_eq_zero q h,
      (a.component false).factor_eq_zero q h,sub_zero]

def expected := ∫ y, a.test y * evolve a.initial (a.t-a.r) y

theorem expected_split : a.expected =
    (a.component true).expected - (a.component false).expected := by
  have hi (j : Bool) : Integrable
      (fun y => a.test y * evolve (a.component j).initial (a.t-a.r) y) := by
    simpa only [Datum.g,component,a.order,ite_true] using (a.component j).pair_finite.1
  unfold expected Datum.expected
  refine Eq.trans ?_ (integral_sub (hi true) (hi false))
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [a.evolve_split (sub_pos.mpr a.order),mul_sub]; rfl)

def field (N : Kernel Ω (Atom Plane)) (α β : ℝ) (x : Plane) (ω : Ω) :=
  (a.component true).field N α β x ω - (a.component false).field N α β x ω

def X (N : Kernel Ω (Atom Plane)) (α β : ℝ) :=
  Ordered.test a.test (a.field N α β)

def Y (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :=
  (a.component true).Y hN w - (a.component false).Y hN w

theorem X_split (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    a.X N α β =ᵐ[P] (a.component true).X N α β - (a.component false).X N α β := by
  have hi (j : Bool) := ((a.component j).field_integrable hN ha ha' hβ).prod_left_ae
  filter_upwards [hi true,hi false] with ω hp hn
  simp only [X,Datum.X,field,Ordered.test,mul_sub,Pi.sub_apply]
  exact integral_sub hp hn

theorem X_int (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) : Integrable (a.X N α β) P :=
  (((a.component true).X_int hN ha ha' hβ).sub
    ((a.component false).X_int hN ha ha' hβ)).congr (a.X_split hN ha ha' hβ).symm

theorem X_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) :
    (∫ ω, a.X N α β ω ∂P) = a.expected := by
  have hi (j : Bool) := (a.component j).X_int hN ha ha' hβ
  refine (integral_congr_ae (a.X_split hN ha ha' hβ)).trans ((integral_sub (hi true) (hi false)).trans ?_)
  rw [(a.component true).X_mean hN ha ha' hβ,(a.component false).X_mean hN ha ha' hβ,
    a.expected_split]

theorem Y_mem (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) : MemLp (a.Y hN w) 2 P :=
  ((a.component true).Y_mem hN w).sub ((a.component false).Y_mem hN w)

theorem Y_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (w : Ordered.AdmissibleData α β L (a.t-a.r) T κ G) :
    (∫ ω, a.Y hN w ω ∂P) = a.expected := by
  have hi (j : Bool) := ((a.component j).Y_mem hN w).integrable (by norm_num)
  refine (integral_sub (hi true) (hi false)).trans ?_
  rw [(a.component true).Y_mean hN w,
    (a.component false).Y_mean hN w,a.expected_split]

end Input
end NonlinearEW.Positive
