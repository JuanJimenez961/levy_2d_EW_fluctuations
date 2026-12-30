import NonlinearEW.ThinMonotone
import NonlinearEW.PositiveConstants

/-! The subcritical comparison uses a bounded continuous test. No
uniform moment of order greater than one is needed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator

def bounded : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun x => min (max x 0) 1, by fun_prop⟩ 1 (by
    intro x y
    rw [Real.dist_eq]
    change |min (max x 0) 1 - min (max y 0) 1| ≤ 1
    exact abs_sub_le_iff.mpr ⟨by have := le_min (le_max_right y (0:ℝ)) zero_le_one
                                 linarith [min_le_right (max x 0) 1],
                               by have := le_min (le_max_right x (0:ℝ)) zero_le_one
                                  linarith [min_le_right (max y 0) 1]⟩)

def logVariance (g : ℝ) := A (g/(4*Real.pi))
def lognormal (g x : ℝ) := Real.exp (Real.sqrt (logVariance g)*x - logVariance g / 2)

theorem diverging_parameter : Tendsto logVariance (𝓝[<] critical) atTop := by
  have ht : Tendsto (fun g : ℝ => g/(4*Real.pi)) (𝓝[<] critical) (𝓝[<] radius) := by
    have hp : 0 < 4*Real.pi := by positivity
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hl : Tendsto (fun g : ℝ => g) (𝓝[<] critical) (𝓝 critical) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [critical, mul_div_cancel_left₀ _ hp.ne'] using hl.div_const (4*Real.pi)
    filter_upwards [self_mem_nhdsWithin] with g hg
    exact (div_lt_iff₀' hp).mpr hg
  exact Positive.tendsto_A_radius.comp ht

lemma vanish (x : ℝ) : Tendsto (fun g => lognormal g x) (𝓝[<] critical) (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  refine tendsto_atBot.mpr (fun b => ?_)
  filter_upwards [diverging_parameter.eventually
    (eventually_ge_atTop (max 0 (4*(x^2-b))))] with g hg
  have h := Real.sq_sqrt (le_trans (le_max_left _ _) hg)
  have h' := (le_max_right _ _).trans hg
  nlinarith [sq_nonneg (Real.sqrt (logVariance g)/2 - x)]

theorem expected_vanish :
    Tendsto (fun g => ∫ x, bounded (lognormal g x) ∂gaussianReal 0 1)
      (𝓝[<] critical) (𝓝 0) := by
  have h : ∀ g, Measurable (fun x => bounded (lognormal g x)) := fun g =>
    bounded.continuous.measurable.comp (by unfold lognormal; fun_prop)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ:=gaussianReal 0 1) (F:=fun g x => bounded (lognormal g x)) (f:=fun _ => (0:ℝ))
    (l:=𝓝[<] critical) (fun _ => (1:ℝ))
    (Eventually.of_forall fun g => (h g).aestronglyMeasurable)
    (Eventually.of_forall fun g => ae_of_all _ fun x => by
      change ‖min (max (lognormal g x) 0) 1‖ ≤ (1:ℝ)
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
      exact min_le_right _ _) (integrable_const (1:ℝ))
    (ae_of_all _ fun x => by
      have hl := (bounded.continuous.tendsto 0).comp (vanish x)
      have h0 : bounded 0 = 0 := by change min (max (0:ℝ) 0) 1 = 0; simp
      rwa [h0] at hl)
  simpa only [integral_zero] using ht

section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {q : SpaceTime 2} {g : ℝ}

lemma score_tendsto (h : TendstoInDistribution
    (fun n => Profile.flat.full (N n) (α n) (β n) q) atTop (lognormal g) P (gaussianReal 0 1)) :
    Tendsto (fun n => score (P n) (N n) (α n) (β n) q)
      atTop (𝓝 (∫ x, bounded (lognormal g x) ∂gaussianReal 0 1)) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto bounded
  change Tendsto (fun n => ∫ x, bounded x ∂(P n).map (Profile.flat.full (N n) (α n) (β n) q))
    atTop (𝓝 (∫ x, bounded x ∂(gaussianReal 0 1).map (lognormal g))) at ht
  rw [integral_map h.aemeasurable_limit bounded.continuous.aestronglyMeasurable] at ht
  apply ht.congr
  intro n
  rw [integral_map (h.forall_aemeasurable n) bounded.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  change min (max (Profile.flat.full (N n) (α n) (β n) q ω) 0) (1:ℝ) = _
  rw [max_eq_left (Profile.flat.full_nonneg _ _)]

end
end NonlinearEW.Thinning
