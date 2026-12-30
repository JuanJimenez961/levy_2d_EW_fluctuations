import NonlinearEW.PointPower
import NonlinearEW.PastCollapse

/-! Diverging effective coupling. This argument does not require the
lognormal limit at any fixed subcritical parameter. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (ht : Tendsto α atTop (𝓝 2)) (hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0))


variable (t : ℕ → ℝ) (x : ℕ → Space 2) (hp : ∀ n, 0 < t n)
  (hg : Tendsto (fun n => (t n)^(2-α n) * NonlinearEW.g (α n) (strength (α n) (β n))) atTop atTop)

include hN hα h₂ hβ hp hg in
theorem score_zero :
    Tendsto (fun n => Thinning.score (P n) (N n) (α n) (β n) (t n,x n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun ε hε => ?_⟩
  · exact Eventually.of_forall fun n => hb.trans_le (Thinning.score_nn _ _ _ _ _)
  have hi := hg.const_mul_atTop (pow_pos hε 6)
  filter_upwards [hi.eventually (eventually_gt_atTop powerConst)] with n hn
  by_contra! h
  apply hn.not_ge
  refine le_trans ?_ (score_power (hN n) (hα n) (h₂ n) (hβ n) (hp n) (x n))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le h _)
    (mul_nonneg (Real.rpow_nonneg (hp n).le _) (g_pos (h₂ n) (strength_pos (hα n) (hβ n))).le)

theorem probability_of_score_zero {q : ℕ → SpaceTime 2}
    (h : Tendsto (fun n => Thinning.score (P n) (N n) (α n) (β n) (q n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (P n).real {ω | ε ≤ Profile.flat.full (N n) (α n) (β n) (q n) ω})
      atTop (𝓝 0) := by
  have hm : 0 < min ε 1 := lt_min he zero_lt_one
  have hh := h.div_const (min ε 1)
  rw [zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => measureReal_nonneg) ?_
  intro n
  let U := Profile.flat.full (N n) (α n) (β n) (q n)
  have hi : Integrable (fun ω => min (U ω) 1) (P n) := by
    refine (integrable_const (1:ℝ)).mono'
      ((Profile.flat.full_at (q n)).min measurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Profile.flat.full_nonneg _ _) zero_le_one)]
    exact min_le_right _ _
  have hn : 0 ≤ᵐ[P n] (fun ω => min (U ω) 1) :=
    ae_of_all _ (fun _ => le_min (Profile.flat.full_nonneg _ _) zero_le_one)
  refine (le_div_iff₀' hm).mpr (le_trans ?_ (mul_meas_ge_le_integral_of_nonneg hn hi (min ε 1)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun ω (hω : ε ≤ U ω) =>
    show min ε 1 ≤ min (U ω) 1 from min_le_min hω le_rfl)) hm.le

include hN hα h₂ hβ hp hg in
theorem pointwise {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (P n).real {ω | ε ≤ Profile.flat.full (N n) (α n) (β n) (t n,x n) ω})
      atTop (𝓝 0) :=
  probability_of_score_zero (q:=fun n => (t n,x n))
    (score_zero hN hα h₂ hβ t x hp hg) he

variable (hd : Tendsto (fun n => NonlinearEW.g (α n) (strength (α n) (β n))) atTop atTop)

include hN hα h₂ hβ ht hd in
theorem collapse_atTop : collapse P N α β := by
  rintro ⟨T,y⟩ hT
  have hy : 0 < T := hT
  have ha := (tendsto_const_nhds (x:=T)).rpow (ht.const_sub 2) (Or.inl hy.ne')
  rw [sub_self,Real.rpow_zero] at ha
  exact score_zero hN hα h₂ hβ (fun _ => T) (fun _ => y)
    (fun _ => hy) (ha.pos_mul_atTop zero_lt_one hd)

include hN hα h₂ hβ ht hs hd in
theorem escape_atTop (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hμ : 0 < Compensator.mass D)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (P n).real {ω | |D.fluctuation (N n) (α n) (β n) ω| ≤ r})
      atTop (𝓝 0) :=
  Compensator.escape hN hα h₂ hβ ht hs D hn hμ (collapse_atTop hN hα h₂ hβ ht hd) hr

end Point
end NonlinearEW.Compensator
