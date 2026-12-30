import NonlinearEW.FlatPower
import StablePAM.Solution.PointSourceTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/- Positivity of the heat variance. Apply this result to the variance
   hypotheses in Flat.wasserstein_power and Flat.wasserstein_small.
   The input h may change sign. -/
open MeasureTheory ProbabilityTheory StablePAM Filter Set NonlinearEW
open scoped Topology NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace NonlinearEW.Flat
variable (D : Flat.Probe)

private theorem heat_duality (f : Space 2 →ᵇ ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, f x * evolve D.h r x) = ∫ y, evolve (fun x => f x) r y * D.h y := by
  have h := heat_int_pair D.measurable D.integrable hr
  change Integrable _ ((volume : Measure (Space 2)).prod volume) at h
  have hi : Integrable (fun p : Space 2 × Space 2 =>
      (density r p.1 p.2 * D.h p.2) * f p.1)
      ((volume : Measure (Space 2)).prod volume) :=
    h.mul_bdd (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm p.1)
  calc
    _ = ∫ x, ∫ y, (density r x y * D.h y) * f x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [evolve,integral_mul_const, mul_comm]
    _ = ∫ y, ∫ x, (density r x y * D.h y) * f x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [fun x => density_symm r x y, fun x => mul_right_comm (density r y x) (D.h y) (f x)]
      rw [integral_mul_const, evolve]

private theorem heat_trace (f : Space 2 →ᵇ ℝ) :
    Tendsto (fun r => ∫ x, f x * evolve D.h r x) (𝓝[>] 0)
      (𝓝 (∫ y, f y * D.h y)) := by
  have hl : Tendsto (fun r => ∫ y, evolve (fun x => f x) r y * D.h y)
      (𝓝[>] 0) (𝓝 (∫ y, f y * D.h y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖f‖ * ‖D.h y‖)
    · filter_upwards with r
      exact (((measurable_evolve f.continuous.measurable).comp
        (show Measurable (fun y : Space 2 => (r,y)) by fun_prop)).mul
          D.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_of_all _ fun y => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (evolve_bound f.continuous.measurable f.norm_coe_le_norm hr y) (norm_nonneg _)
    · exact D.integrable.norm.const_mul _
    · refine ae_of_all _ fun y => ?_
      have hm : Tendsto (fun r => evolve (fun x => f x) r y) (𝓝[>] 0) (𝓝 (f y)) := by
        simp_rw [evolve, fun r x => density_symm r y x]
        exact tendsto_heat_test_dirac y f
      exact hm.mul_const _
  exact hl.congr' (eventually_mem_nhdsWithin.mono fun r hr => (heat_duality D f hr).symm)

/-- A positive-time tested heat kernel has zero variance only for the a.e. zero test. -/
theorem zero_of_variance_zero (hv : D.data.o.asTest.variance = 0) :
    ∀ᵐ x, D.h x = 0 := by
  let B := D.data.o.asTest
  have hz : ∫ q, (B.val q)^2 = 0 := congrArg (fun v : ℝ≥0 => (v : ℝ)) hv
  have hae : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure (Space 2))), D.phi q = 0 := by
    have hs := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) B.sq).mp hz
    change ∀ᵐ q : SpaceTime 2, D.phi q = 0
    filter_upwards [hs] with q hq
    change B.val q ^ 2 = (0:ℝ) at hq
    rw [← D.kernel]
    exact sq_eq_zero_iff.mp hq
  have ht := Measure.ae_ae_of_ae_prod hae
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero D.integrable.locallyIntegrable
  intro g hg hgc
  obtain ⟨C,hC⟩ := hgc.exists_bound_of_continuous hg.continuous
  let f : Space 2 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g,hg.continuous⟩ (C+C)
    (fun x y => (dist_le_norm_add_norm (g x) (g y)).trans (add_le_add (hC x) (hC y)))
  change (∫ y, f y * D.h y) = 0
  by_contra he
  have hne := (heat_trace D f).eventually (isOpen_ne.mem_nhds he)
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hne
  have hlt : max 0 (D.t-δ) < D.t := max_lt D.ht (sub_lt_self _ hδ)
  have hfreq : ∃ᵐ s : ℝ, s ∈ Ioo (max 0 (D.t-δ)) D.t :=
    frequently_ae_mem_iff.mpr (isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr hlt))
  obtain ⟨s,hs,hx⟩ := (hfreq.and_eventually ht).exists
  have hs' : s ∈ Ioo 0 D.t := ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  have hr : D.t-s ∈ Ioo 0 δ := ⟨sub_pos.mpr hs.2,by
    have : D.t-δ < s := (le_max_right _ _).trans_lt hs.1
    linarith⟩
  apply hsub hr
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with x hx'
  simpa [Flat.Probe.phi,hs'] using congrArg (fun v => f x * v) hx'

theorem variance_pos (h : 0 < ∫ x, (D.h x)^2) :
    0 < D.data.o.asTest.variance := by
  by_contra! hn
  have hz := zero_of_variance_zero D (le_antisymm hn (by positivity))
  have hv : (∫ x, (D.h x)^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  exact h.ne' hv

open NonlinearEW.Flat NonlinearEW.White
variable {α β : ℕ → ℝ}

theorem weak_rate (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)) atTop (𝓝 0))
    (hh : 0 < ∫ x, (D.h x)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * errorScale (α n) (β n)) := by
  exact wasserstein_power D hN ha hb hβ h ((weak_iff ha hb hβ h).mpr hg) (variance_pos D hh)

theorem small_rate (D : Probe)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => β n / (2 - α n)^2) atTop (𝓝 0))
    (hh : 0 < ∫ x, (D.h x)^2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (c * (2-α n)) ≤ wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ∧
      wassersteinOne ((P n).map (D.fluctuation (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) ≤ ENNReal.ofReal (C * (2-α n)) := by
  exact wasserstein_small D hN ha hb hβ h ((small_iff ha hb hβ h).mpr hg) (variance_pos D hh)

end NonlinearEW.Flat
