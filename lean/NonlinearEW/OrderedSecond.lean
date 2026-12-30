import NonlinearEW.OrderedSeries
import NonlinearEW.OrderedChaos

/-!
# From deterministic energy to an actual square-integrable chaos

This construction adds the constant order zero to the centered L² sum.
If the first-moment criterion also holds, the result agrees almost surely
with the absolutely convergent pathwise series.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom X)} [IsSFiniteKernel N] [SigmaFinite μ]
  {k l : ℕ} {s t : ℝ} {F G : Path X → ℝ}
variable {K : ℕ → Path X → ℝ} {H : Env X → ℝ} {B : ℝ}

def squareMass (μ : Measure (Atom X)) (t : ℝ) (K : ℕ → Path X → ℝ) (n : ℕ) :=
  ∫⁻ p, ‖K (n+1) p‖ₑ ^ 2 ∂simplex μ (n+1) t

structure SecondSeries (μ : Measure (Atom X)) (t : ℝ) (K : ℕ → Path X → ℝ) : Prop where
  meas : ∀ n, Measurable (K n)
  finite : (∑' n : ℕ, ∫⁻ p, ‖K (n+1) p‖ₑ ^ 2 ∂simplex μ (n+1) t) ≠ ∞

namespace SecondSeries

omit [SigmaFinite μ] in
lemma term_finite (h : SecondSeries μ t K) (n : ℕ) : squareMass μ t K n ≠ ∞ :=
  ne_top_of_le_ne_top h.finite (le_tsum _ n)

omit [SigmaFinite μ] in
lemma kernel_memLp (h : SecondSeries μ t K) (n : ℕ) :
    MemLp (K (n+1)) 2 (simplex μ (n+1) t) := by
  refine (memLp_two_iff_integrable_sq (h.meas _).aestronglyMeasurable).mpr
    ⟨((h.meas _).pow_const _).aestronglyMeasurable,?_⟩
  change (∫⁻ p, ‖K (n+1) p ^ 2‖ₑ ∂simplex μ (n+1) t) < ∞
  simp only [eNorm_pow]
  exact (h.term_finite n).lt_top

def orders (h : SecondSeries μ t K) : Orders μ t := fun n =>
  (h.kernel_memLp n).toLp (K (n+1))

omit [SigmaFinite μ] in
lemma orders_ae (h : SecondSeries μ t K) (n : ℕ) :
    h.orders n =ᵐ[simplex μ (n+1) t] K (n+1) :=
  (h.kernel_memLp n).coeFn_toLp

omit [SigmaFinite μ] in
lemma energy_eq (h : SecondSeries μ t K) (n : ℕ) :
    energy h.orders n = (squareMass μ t K n).toReal := by
  have hm : Measurable (fun p => K (n+1) p ^ 2) := (h.meas _).pow_const _
  refine Eq.trans (integral_congr_ae ((h.orders_ae n).mono fun p hp =>
    congrArg (fun x : ℝ => x^2) hp)) ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hm.aestronglyMeasurable,squareMass]
  apply congrArg ENNReal.toReal
  exact lintegral_congr fun p => by
    rw [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]

omit [SigmaFinite μ] in
theorem summable (h : SecondSeries μ t K) : Summable (energy h.orders) := by
  rw [funext h.energy_eq]
  exact ENNReal.summable_toReal h.finite

/-- The sum including its deterministic order-zero term. -/
def value (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) (ω : Ω) :=
  K 0 0 + series hN h.orders ω

theorem measurable_value (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) :
    Measurable (h.value hN) :=
  measurable_const.add (Lp.stronglyMeasurable _).measurable

theorem value_memLp (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) :
    MemLp (h.value hN) 2 P :=
  (memLp_const _).add (Lp.memLp _)

theorem mean (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) :
    (∫ ω, h.value hN ω ∂P) = K 0 0 := by
  simp only [value]
  rw [integral_add (integrable_const _) ((Lp.memLp (series hN h.orders)).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)),
    series_centered hN h.summable,integral_const,probReal_univ,one_smul,add_zero]

theorem variance (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) :
    (∫ ω, (h.value hN ω - K 0 0)^2 ∂P) = (∑' n, squareMass μ t K n).toReal := by
  simp only [value,add_sub_cancel_left]
  rw [series_energy hN h.summable,funext h.energy_eq,ENNReal.tsum_toReal_eq h.term_finite]

theorem variance_enorm (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ) :
    (∫⁻ ω, ‖h.value hN ω - K 0 0‖ₑ ^ 2 ∂P) = ∑' n, squareMass μ t K n := by
  have hi : Integrable (fun ω => (h.value hN ω - K 0 0)^2) P :=
    (memLp_two_iff_integrable_sq ((h.measurable_value hN).sub measurable_const).aestronglyMeasurable).mp
      ((h.value_memLp hN).sub (memLp_const _))
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)
  rw [h.variance hN,ENNReal.ofReal_toReal (show (∑' n, squareMass μ t K n) ≠ ∞ from h.finite)] at he
  refine Eq.trans (lintegral_congr ?_) he.symm
  intro ω
  rw [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]

theorem integral_ae (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ)
    (h₁ : FirstSeries μ t K) (n : ℕ) :
    integralL2 hN (n+1) t (h.orders n) =ᵐ[P] fun ω => I μ (n+1) t (K (n+1)) (N ω) :=
  integralL2_ae hN ⟨h.meas _,h₁.kernel_integrable _,h.kernel_memLp _⟩

theorem series_ae (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ)
    (h₁ : FirstSeries μ t K) :
    series hN h.orders =ᵐ[P] fun ω => chaos μ t K (N ω) - K 0 0 := by
  let f := fun n => integralL2 hN (n+1) t (h.orders n)
  have he : ∀ᵐ ω ∂P, ∀ n : ℕ, (∑ i ∈ Finset.range n, f i) ω =
      ∑ i ∈ Finset.range n, I μ (i+1) t (K (i+1)) (N ω) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [Lp.coeFn_finsetSum (Finset.range n) f,
      ae_all_iff.mpr (h.integral_ae hN h₁)] with ω hw hω
    rw [hw,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hω i
  refine tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_Lp (hasSum_series hN h.summable).tendsto_sum_nat)
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable _) ?_)
  filter_upwards [he,h₁.hasSum_ae hN] with ω hw hω
  change Tendsto (fun n => (∑ i ∈ Finset.range n, f i) ω) atTop (𝓝 (chaos μ t K (N ω) - K 0 0))
  simp_rw [hw]
  have ha := hω.summable.tsum_eq_zero_add
  rw [← hω.tsum_eq,ha,I_zero,add_sub_cancel_left]
  exact ((summable_nat_add_iff 1).mpr hω.summable).hasSum.tendsto_sum_nat

theorem value_ae (h : SecondSeries μ t K) (hN : SatisfiesMecke N P μ)
    (h₁ : FirstSeries μ t K) :
    h.value hN =ᵐ[P] fun ω => chaos μ t K (N ω) := by
  filter_upwards [h.series_ae hN h₁] with ω he
  rw [value,he,add_sub_cancel]

end SecondSeries
end NonlinearEW.Ordered
