import NonlinearEW.OrderedSubcritical
import NonlinearEW.MildBridge

/-!
# Pointwise part of the companion theorem

The flat predictable mild solution, evaluated at a fixed positive
spacetime point, converges to the mean-one lognormal law throughout
the half-open subcritical interval. At zero strength this is the
constant one.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.White (Profile strength)
open NonlinearEW.Positive (critical A)
open NonlinearEW.Thinning (lognormal)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} {v : ℝ}
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2))
    (hk : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 v))

@[simp] theorem lognormal_zero (z : ℝ) : lognormal 0 z = 1 := by
  simp [lognormal,Thinning.logVariance]

include hN ha hb hβ ht

theorem point_zero
    (h : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
    (q : SpaceTime 2) (hq : 0 < q.1) :
    TendstoInDistribution (fun n => Profile.flat.full (N n) (α n) (β n) q)
      atTop (lognormal 0) P (gaussianReal 0 1) := by
  refine distribution_of_tests (fun _ => (Profile.flat.full_at _).aemeasurable)
    (by simp only [show lognormal 0 = fun _ => 1 from funext lognormal_zero]; fun_prop) ?_
  intro f B hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Flat.flat_point_uniform hN ha hb hβ ht ((Flat.weak_iff ha hb hβ ht).mp h)
    hq hε] with n hn
  have hx := Profile.flat.full_int (q:=q) (hN n) (ha n) (hβ n).le hq.le
  have he := Positive.Normal.lip_diff hx (integrable_const (1:ℝ)) hf.lip
  simp only [Real.dist_eq,lognormal_zero,integral_const,probReal_univ,one_smul] at he ⊢
  exact he.trans_lt (hn q.1 hq.le le_rfl q.2)

include hk

theorem flat_point (hv : v ∈ Ico 0 critical) (q : SpaceTime 2) (hq : 0 < q.1) :
    TendstoInDistribution (fun n => Profile.flat.full (N n) (α n) (β n) q)
      atTop (lognormal v) P (gaussianReal 0 1) := by
  rcases hv.1.eq_or_lt with h|h
  · subst v
    exact point_zero hN ha hb hβ ht hk q hq
  exact point_lognormal hN ha hb hβ ht hk ⟨h,hv.2⟩ q hq

/-- The one-point law for the predictable solution of the flat mild equation. -/
theorem mild_point (hv : v ∈ Ico 0 critical) (t : ℝ) (hpos : 0 < t) (x : Space 2) :
    TendstoInDistribution
      (fun n ω => predictableSolution (α n) (β n) (N n) (⟨t,hpos.le⟩,ω) x)
      atTop (lognormal v) P (gaussianReal 0 1) :=
  (flat_point hN ha hb hβ ht hk hv (t,x) hpos).congr
    (fun n => ((Flat.flat_mild (hN n) (ha n) (hb n) (hβ n).le).2 ⟨t,hpos.le⟩ x).1)
    EventuallyEq.rfl

end NonlinearEW.Ordered
