import NonlinearEW.SobolevDirac
import NonlinearEW.HilbertClosed

/-!
# Local Sobolev topology through a compact exhaustion

The local space is the closed subspace of the countable product of Sobolev
spaces specified by vₙ = χₙ vₙ₊₁ as tempered distributions. Its topology is
the subspace topology. The smooth windows constructed here equal one on
successively larger closed balls and the next equals one on the entire
support of the previous window.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open scoped ContDiff

/-- Real, smooth, compactly supported localization. -/
structure Cutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {s : ℝ}

namespace Cutoff

variable (φ : Cutoff E)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma growth : HasTemperateGrowth (fun x => Complex.ofReal (φ.val x)) :=
  Complex.hasTemperateGrowth_ofReal.comp (φ.compact.hasTemperateGrowth φ.smooth)

def times (ψ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => Complex.ofReal (φ.val x)) ψ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma times_apply (ψ : 𝓢(E,ℂ)) (x : E) :
    φ.times ψ x = φ.val x • ψ x := by
  rw [times,SchwartzMap.smulLeftCLM_apply_apply φ.growth,smul_eq_mul,Complex.real_smul]

def multiply (v : 𝓢'(E,ℂ)) : 𝓢'(E,ℂ) :=
  smulLeftCLM ℂ (fun x => Complex.ofReal (φ.val x)) v

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma multiply_apply (v : 𝓢'(E,ℂ)) (ψ : 𝓢(E,ℂ)) :
    φ.multiply v ψ = v (φ.times ψ) := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma continuous_multiply : Continuous φ.multiply :=
  (smulLeftCLM ℂ (fun x => Complex.ofReal (φ.val x))).continuous

lemma int : Integrable φ.val :=
  φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

lemma sq : Integrable (fun x => (φ.val x)^2) := by
  simp only [pow_two]
  exact (φ.smooth.continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport
    φ.compact.mul_right

end Cutoff

def bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ContDiffBump (0 : E) := ⟨n+1,n+2,by positivity,by linarith⟩

def window (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Cutoff E where
  val := bump E n
  smooth := (bump E n).contDiff
  compact := (bump E n).hasCompactSupport

omit [MeasurableSpace E] [BorelSpace E] in
lemma window_one (n : ℕ) {x : E} (hx : ‖x‖ ≤ (n:ℝ) + 1) : (window E n).val x = 1 :=
  (bump E n).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hx)

omit [MeasurableSpace E] [BorelSpace E] in
lemma window_zero (n : ℕ) {x : E} (hx : (n:ℝ) + 2 ≤ ‖x‖) : (window E n).val x = 0 :=
  (bump E n).zero_of_le_dist (by rw [dist_zero_right]; exact hx)

omit [MeasurableSpace E] [BorelSpace E] in
lemma window_nested (n : ℕ) {x : E} (hx : x ∈ tsupport (window E n).val) :
    (window E (n+1)).val x = 1 := by
  change x ∈ tsupport (bump E n) at hx
  rw [ContDiffBump.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at hx
  apply window_one
  change ‖x‖ ≤ (n:ℝ) + 2 at hx
  push_cast
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
lemma window_absorb (n : ℕ) (x : E) :
    (window E n).val x * (window E (n+1)).val x = (window E n).val x := by
  by_cases h : (window E n).val x = 0
  · rw [h,zero_mul]
  rw [window_nested n (subset_tsupport _ h),mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
lemma window_exhausts {K : Set E} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, (window E n).val x = 1 := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m,hm⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop m] with n hn
  intro x hx
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
  exact window_one n (by linarith [hR x hx])

def localSet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s : ℝ) :
    Set (ℕ → H^{s}(E)) :=
  {v | ∀ n, (v n).toDistr = (window E n).multiply (v (n+1)).toDistr}

abbrev Local (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s : ℝ) :=
  ↥(localSet E s)

theorem localSet_closed (s : ℝ) : IsClosed (localSet E s) := by
  unfold localSet
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq
    ((continuous_toDistr s).comp (continuous_apply n))
    ((window E n).continuous_multiply.comp ((continuous_toDistr s).comp (continuous_apply (n+1))))

theorem localSet_nonempty (s : ℝ) : (localSet E s).Nonempty := by
  refine ⟨fun _ => 0,fun n => ?_⟩
  simp only [BesselPotentialSpace.toDistr_zero, Cutoff.multiply, map_zero]

lemma localSet_iff (v : ℕ → H^{s}(E)) :
    v ∈ localSet E s ↔ ∀ n (ψ : 𝓢(E,ℂ)), test s ψ (v n) =
      test s ((window E n).times ψ) (v (n+1)) := by
  constructor
  · intro h n ψ
    simp only [test_apply,h n,Cutoff.multiply_apply]
  · intro h n
    ext ψ
    exact h n ψ

end NonlinearEW.Sobolev
