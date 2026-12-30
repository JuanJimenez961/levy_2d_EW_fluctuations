import NonlinearEW.PositiveSigma
import NonlinearEW.ThresholdTheorem

/-!
# The linear-coupling example following the sharp threshold theorem

The Gaussian limit and escape statements apply to the tested mild solution.
The boundary case belongs to the escape regime.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Real Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open NonlinearEW.White (strength fluctScale)


theorem below_of_limit_iff {v : ℕ → ℝ} {k : ℝ} (hv : Tendsto v atTop (𝓝 k)) :
    Threshold.below v ↔ k < critical := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (le_of_tendsto hv he).trans_lt hb
  · intro h
    obtain ⟨b,hb,hb'⟩ := exists_between h
    exact ⟨b,hb',(hv.eventually_lt_const hb).mono fun _ he => he.le⟩

theorem above_of_limit_iff {v : ℕ → ℝ} {k : ℝ} (hv : Tendsto v atTop (𝓝 k)) :
    Threshold.above v ↔ critical ≤ k := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hh critical_pos)
    exact (lt_of_le_of_lt (le_max_left ..) hb).not_ge
      (ge_of_tendsto hv (h b ⟨(le_max_right ..).trans_lt hb,hb'⟩))
  · intro h b hb
    exact (hv.eventually_const_lt (hb.2.trans_le h)).mono fun _ he => he.le

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) White.Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {b k : ℝ}

variable (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (ht : Tendsto α atTop (𝓝 2))
  (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < ∫ x, D.h x)
include hN hα h₂ ht hn hμ

/-- For each prescribed subcritical Gaussian law, the necessary and
sufficient condition on the original coupling. No prior assumption on
the fluctuation scale or convergence of the coupling is made. -/
theorem coupling_gaussian_iff (hβ : ∀ n, 0 < β n) (hk : k ∈ Ico 0 critical) :
    TendstoInDistribution (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 ((sigma k ^ 2).toNNReal * Sharp.variance D)) ↔
      Tendsto (fun n => β n / (2-α n)) atTop (𝓝 (√(k/2))) := by
  rw [sigma_sq hk,Threshold.gaussian_iff hN hα h₂ hβ ht D hn hμ hk]
  exact (ratio_iff_effective
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall h₂⟩)
    (Eventually.of_forall fun n => (hβ n).le) hk.1).symm

/-- The conclusion is unchanged when the coupling is only asymptotically
linear, and also applies when its limiting slope is zero. -/
theorem slope_threshold (hβ : ∀ n, 0 < β n) (hb : 0 ≤ b)
    (hl : Tendsto (fun n => β n/(2-α n)) atTop (𝓝 b)) :
    (IsTightMeasureSet (Set.range fun n =>
        (P n).map (Flat.mildObservation D (N n) (α n) (β n))) ↔ b < betaStar) ∧
    (b < betaStar → TendstoInDistribution
      (fun n => Flat.mildObservation D (N n) (α n) (β n))
      atTop id P (gaussianReal 0 ((sigma (2*b^2) ^ 2).toNNReal * Sharp.variance D))) ∧
    (betaStar ≤ b → ∀ r : ℝ, 0 < r → Tendsto
      (fun n => (P n).real {ω | |Flat.mildObservation D (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0)) := by
  have ha : Tendsto α atTop (𝓝[<] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall h₂⟩
  have hg := effective_tendsto ha (Eventually.of_forall fun n => (hβ n).le) hl
  have hs := fluctScale_tendsto_zero ha (Eventually.of_forall hβ) hg
  refine ⟨(Threshold.tightness hN hα h₂ hβ ht hs D hn hμ).trans
    ((below_of_limit_iff hg).trans (betaStar_iff hb)),?_,?_⟩
  · intro h
    have hk := betaStar_subcritical (show b ∈ Ico 0 betaStar from ⟨hb,h⟩)
    rw [sigma_sq hk]
    exact (Threshold.gaussian_iff hN hα h₂ hβ ht D hn hμ hk).mpr hg
  · intro h r hr
    exact Threshold.critical_escape hN hα h₂ hβ ht hs D hn hμ
      ((above_of_limit_iff hg).mpr ((betaStar_above hb).mpr h)) hr

/-- The example for `β_α = b (2-α)`, with `betaStar = √(2π exp(-γ))`. -/
theorem linear_example (hb : 0 < b) :
    Tendsto (fun n => g (α n) (strength (α n) (b*(2-α n)))) atTop (𝓝 (2*b^2)) ∧
    (fun n => fluctScale (α n) (b*(2-α n))) ~[atTop] (fun n => b*√(2*(2-α n))) ∧
    Tendsto (fun n => fluctScale (α n) (b*(2-α n))) atTop (𝓝 0) ∧
    (IsTightMeasureSet (Set.range fun n =>
        (P n).map (Flat.mildObservation D (N n) (α n) (b*(2-α n)))) ↔ b < betaStar) ∧
    (b < betaStar → TendstoInDistribution
      (fun n => Flat.mildObservation D (N n) (α n) (b*(2-α n)))
      atTop id P (gaussianReal 0 ((sigma (2*b^2) ^ 2).toNNReal * Sharp.variance D))) ∧
    (betaStar ≤ b → ∀ r : ℝ, 0 < r → Tendsto
      (fun n => (P n).real {ω | |Flat.mildObservation D (N n) (α n) (b*(2-α n)) ω| ≤ r})
      atTop (𝓝 0)) := by
  have ha : Tendsto α atTop (𝓝[<] 2) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall h₂⟩
  obtain ⟨hg,he,hs⟩ := linear_coupling_limit ha hb
  exact ⟨hg,he,hs,slope_threshold hN hα h₂ ht D hn hμ
    (fun n => mul_pos hb (sub_pos.mpr (h₂ n))) hb.le
    (tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (sub_pos.mpr (h₂ n)).ne').symm)⟩

end NonlinearEW.Positive
