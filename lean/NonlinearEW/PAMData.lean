import NonlinearEW.PAMLimit
import NonlinearEW.Transfer

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}


/-- A signed initial function, a test and a response. -/
structure Data where
  o : Observation 2
  f : Response
  df : o.response = f.df

namespace Data
variable (D : Data)

def plus (x : Space 2) := max (D.o.initial x) 0
def minus (x : Space 2) := max (-D.o.initial x) 0

theorem plus_meas : Measurable D.plus := D.o.initMeas.max measurable_const
theorem minus_meas : Measurable D.minus := D.o.initMeas.neg.max measurable_const

theorem plus_le (x : Space 2) : D.plus x ≤ D.o.C :=
  max_le ((le_abs_self _).trans (D.o.initBdd x)) D.o.nn

theorem minus_le (x : Space 2) : D.minus x ≤ D.o.C :=
  max_le ((neg_le_abs _).trans (D.o.initBdd x)) D.o.nn

def m : Profile := Profile.fromInitial D.plus D.plus_meas D.o.nn D.plus_le
def n : Profile := Profile.fromInitial D.minus D.minus_meas D.o.nn D.minus_le

theorem evolution {t : ℝ} (ht : 0<t) (x : Space 2) :
    D.m.real (t,x) - D.n.real (t,x) = evolve D.o.initial t x := by
  have h₁ (x : Space 2) : 0 ≤ D.plus x := le_max_right _ _
  have h₂ (x : Space 2) : 0 ≤ D.minus x := le_max_right _ _
  have hi₁ := (int_density ht x).mul_bdd D.plus_meas.aestronglyMeasurable
    (ae_of_all _ (fun y => (Real.norm_of_nonneg (h₁ y)).trans_le (D.plus_le y)))
  have hi₂ := (int_density ht x).mul_bdd D.minus_meas.aestronglyMeasurable
    (ae_of_all _ (fun y => (Real.norm_of_nonneg (h₂ y)).trans_le (D.minus_le y)))
  unfold m n
  rw [Profile.fromInitial_real _ _ _ _ h₁ _ ht, Profile.fromInitial_real _ _ _ _ h₂ _ ht]
  unfold evolve
  rw [← integral_sub hi₁ hi₂]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [plus,minus]
  rw [← mul_sub]
  rcases le_total (D.o.initial y) 0 with hy|hy
  · simp [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
  · simp [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]

def u (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (q : SpaceTime 2) (ω : Ω) :=
  D.m.full N α β q ω - D.n.full N α β q ω

def uCut (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (k : ℕ) (q : SpaceTime 2) (ω : Ω) :=
  D.m.step N α β q k ω - D.n.step N α β q k ω

def delta (x : Space 2) (v : ℝ) : ℝ :=
  D.o.test x * (D.f.f v - D.f.f (evolve D.o.initial D.o.time x))

def observation (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (ω : Ω) : ℝ :=
  ∫ x, D.delta x (D.u N α β (D.o.time,x) ω)

def observationCut (N : Kernel Ω (Atom (Space 2))) (α β : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∫ x, D.delta x (D.uCut N α β k (D.o.time,x) ω)

theorem u_mean (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0≤β) {t : ℝ} (ht : 0<t) (x : Space 2) :
    ∫ ω, D.u N α β (t,x) ω ∂P = evolve D.o.initial t x := by
  have hq : 0 ≤ ((t,x) : SpaceTime 2).1 := ht.le
  unfold u
  rw [integral_sub (D.m.full_int hN hα hβ hq) (D.n.full_int hN hα hβ hq),
    D.m.full_mean hN hα h₂ hβ hq, D.n.full_mean hN hα h₂ hβ hq, D.evolution ht]

end Data
end White
end NonlinearEW
