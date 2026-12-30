import NonlinearEW.SharpUpperRate

/-!
# Sharp upper Wasserstein estimate for the tested planar flat solution

The first two compensated terms are kept together in the Stein equation.
The higher orders contribute at most the contraction cost, uniformly as
the lower cutoff is removed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

theorem finite_upper (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (hmax : Stein.cutoff α ≤ cutHeight β)
    (hc : cost α β (mid α) D.t ≤ 1/4) (hv : 0 < variance D) :
    wassersteinOne (P.map (D.fluctuation N α β)) (gaussianReal 0 (variance D)) ≤
      ENNReal.ofReal (totalError D α β) := by
  have hm : Measurable (D.fluctuation N α β) := by
    rw [← D.normalization]
    exact D.data.normalized_meas
  have hi : Integrable (D.fluctuation N α β) P := by
    rw [← D.normalization]
    exact D.data.normalized_int hN hα h₂ hβ.le
  have : IsProbabilityMeasure (P.map (D.fluctuation N α β)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply wassersteinOne_le_of_lipschitz
    ((integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi)
    (gaussian_int _)
  intro f hf
  rw [integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable]
  exact full_bound D hN hα h₂ hβ hmax hc hv hf

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))

include hN ha hb hβ h hg

/-- An explicit eventual constant valid also for signed probes with positive
heat variance. -/
theorem eventual_upper (hv : 0 < variance D) :
    ∀ᶠ n in atTop, wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
      (gaussianReal 0 (variance D)) ≤ ENNReal.ofReal
        (upperConst D * (2-α n + g (α n) (strength (α n) (β n)))) := by
  have h₁ := cost_limit ha hb hβ h D.ht hg
  rw [mul_zero] at h₁
  have h₂ := factor_limit h D.ht
  rw [factor_two] at h₂
  have hs : Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0) := scale_limit hb h hg
  filter_upwards [h.eventually (lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num)),
    h₁.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    h₂.eventually (gt_mem_nhds (lt_add_one (4/Real.pi))),
    hs.eventually (gt_mem_nhds zero_lt_one),
    beta_small ha (strength_limit hb h hg)] with n hn hc hf hx hy
  have hm := ceiling_le (ha n) (hb n) (hβ n) (M:=1) (by rw [one_mul]; exact hx.le)
  rw [one_mul] at hm
  refine (finite_upper D (hN n) (ha n) (hb n) (hβ n) hm hc.le hv).trans
    (ENNReal.ofReal_le_ofReal (total_rate D hn.le (hb n) (hβ n) hx.le hv ?_))
  rw [cost_eq (hβ n) hy]
  exact mul_le_mul_of_nonneg_right hf.le (g_pos (hb n) (strength_pos (ha n) (hβ n))).le

theorem sharp_upper (hh : 0 < ∫ x, D.h x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤
        ENNReal.ofReal (C * (2-α n + g (α n) (strength (α n) (β n)))) :=
  ⟨upperConst D,upperConst_pos D (variance_positive D hh),
    eventual_upper D hN ha hb hβ h hg (variance_positive D hh)⟩

/-- The upper half of the sharp rate, for the predictable mild solution. -/
theorem sharp_upper_mild (hh : 0 < ∫ x, D.h x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (Flat.mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤
        ENNReal.ofReal (C * (2-α n + g (α n) (strength (α n) (β n)))) := by
  obtain ⟨C,hC,he⟩ := sharp_upper D hN ha hb hβ h hg hh
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with n hn
  rw [Flat.tested_mild_law D (hN n) (ha n) (hβ n).le]
  exact hn

end NonlinearEW.Sharp
