import NonlinearEW.ThinLaw
import NonlinearEW.PastCollapse

/-! Transfer of pointwise collapse and escape from the subcritical point laws. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White NonlinearEW.Positive NonlinearEW.Compensator


def betaAt (α v : ℝ) := coupling α α (v * (2-α)^2)

lemma betaAt_pos {α v : ℝ} (ha : 1 < α) (hb : α < 2) (hv : 0 < v) :
    0 < betaAt α v := by
  unfold betaAt coupling
  have h := sub_pos.mpr hb
  have h' := zero_lt_one.trans ha
  positivity

lemma strength_betaAt {α v : ℝ} (ha : 1 < α) (hv : 0 < v) :
    strength α (betaAt α v) = v * (2-α)^2 :=
  coupling_eq (zero_lt_one.trans ha) (zero_lt_one.trans ha) (by positivity)

lemma betaAt_le {α v β : ℝ} (ha : 1 < α) (hb : α < 2) (hc : 0 < β) (hv : 0 < v)
    (h : v ≤ NonlinearEW.g α (strength α β)) : betaAt α v ≤ β := by
  have hp := zero_lt_one.trans ha
  rw [← Real.rpow_le_rpow_iff (betaAt_pos ha hb hv).le hc.le hp, ← mul_le_mul_iff_right₀ hp]
  change strength α _ ≤ strength α β
  rw [strength_betaAt ha hv]
  exact (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb))).mp h

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))


def subcriticalLaws (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (N : (n : ℕ) → Kernel (Ω n) (Jump 2)) [∀ n, IsSFiniteKernel (N n)] (α : ℕ → ℝ) :=
  ∀ v ∈ Ioo 0 critical, ∀ q : SpaceTime 2, 0 < q.1 →
    TendstoInDistribution (fun n => Profile.flat.full (N n) (α n) (betaAt (α n) v) q)
      atTop (lognormal v) P (gaussianReal 0 1)

variable (hc : subcriticalLaws P N α)
  (hg : ∀ v ∈ Ioo 0 critical, ∀ᶠ n in atTop, v ≤ NonlinearEW.g (α n) (strength (α n) (β n)))

include hN hα h₂ hβ hc hg in
theorem collapse_of_laws : collapse P N α β := by
  intro q hq
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun ε hε => ?_⟩
  · filter_upwards with n using hb.trans_le
      (integral_nonneg fun _ => le_min (Profile.flat.full_nonneg _ _) zero_le_one)
  obtain ⟨v,hv,hl⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT critical_pos)).and
    (expected_vanish.eventually (gt_mem_nhds hε))).exists
  have hu := score_tendsto (hc v hv q hq)
  filter_upwards [hg v hv,hu.eventually (gt_mem_nhds hl)] with n hy hz
  exact (score_mono (hN n) (hα n) (h₂ n) (betaAt_pos (hα n) (h₂ n) hv.1)
    (betaAt_le (hα n) (h₂ n) (hβ n) hv.1 hy) hq).trans_lt hz

include hN hα h₂ hβ ht hs hc hg in
theorem escape_of_laws (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < Compensator.mass D)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (P n).real {ω | |D.fluctuation (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0) :=
  escape hN hα h₂ hβ ht hs D hn hμ (collapse_of_laws hN hα h₂ hβ hc hg) hr

end NonlinearEW.Thinning
