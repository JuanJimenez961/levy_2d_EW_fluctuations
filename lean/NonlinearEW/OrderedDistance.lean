import NonlinearEW.OrderedSecond

/-!
# Distances between square-integrable ordered chaoses

Any measurable pointwise domination by a deterministic square-summable
family preserves the criterion. The squared distance of two centered
series is the exact deterministic energy of the kernel difference.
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
variable {J : ℕ → Path X → ℝ}

namespace SecondSeries

omit [SigmaFinite μ] in
lemma mono (h : SecondSeries μ t K) (hm : ∀ n, Measurable (J n))
    (hdom : ∀ n p, ‖J (n+1) p‖ₑ ≤ ‖K (n+1) p‖ₑ) :
    SecondSeries μ t J :=
  ⟨hm,ne_top_of_le_ne_top h.finite (tsum_le_tsum fun n =>
    lintegral_mono fun p => pow_le_pow_left' (hdom n p) _)⟩

lemma norm_sub_sq (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  rw [← eNorm_pow,← eNorm_pow,← eNorm_pow,
    Real.eNorm_eq_ofReal (sq_nonneg _),Real.eNorm_eq_ofReal (sq_nonneg _),
    Real.eNorm_eq_ofReal (sq_nonneg _),← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a+b)])

omit [SigmaFinite μ] in
theorem sub (h : SecondSeries μ t K) (h' : SecondSeries μ t J) :
    SecondSeries μ t (K - J) := by
  refine ⟨fun n => (h.meas n).sub (h'.meas n),?_⟩
  have hh := ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n:=2))
    (ENNReal.add_ne_top.mpr ⟨h.finite,h'.finite⟩)
  rw [← tsum_add,← ENNReal.tsum_mul_left] at hh
  refine ne_top_of_le_ne_top hh (tsum_le_tsum fun n => ?_)
  rw [← lintegral_add_left ((h.meas (n+1)).eNorm.pow_const (2:ℕ)),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono fun p => norm_sub_sq _ _

omit [SigmaFinite μ] in
lemma orders_sub (h : SecondSeries μ t K) (h' : SecondSeries μ t J) (n : ℕ) :
    (h.sub h').orders n = h.orders n - h'.orders n :=
  (h.kernel_memLp n).toLp_sub (h'.kernel_memLp n)

theorem series_sub (h : SecondSeries μ t K) (h' : SecondSeries μ t J)
    (hN : SatisfiesMecke N P μ) :
    series hN (h.sub h').orders = series hN h.orders - series hN h'.orders := by
  rw [series,series,series,← ((summable_iff hN _).mpr h.summable).tsum_sub
    ((summable_iff hN _).mpr h'.summable)]
  refine tsum_congr fun n => ?_
  rw [h.orders_sub h',map_sub]

theorem value_sub (h : SecondSeries μ t K) (h' : SecondSeries μ t J)
    (hN : SatisfiesMecke N P μ) :
    (h.sub h').value hN =ᵐ[P] h.value hN - h'.value hN := by
  filter_upwards [Lp.coeFn_sub (series hN h.orders) (series hN h'.orders)] with ω hw
  simp only [value,series_sub h h',hw,Pi.sub_apply]
  ring

theorem distance (h : SecondSeries μ t K) (h' : SecondSeries μ t J)
    (hN : SatisfiesMecke N P μ) (h₀ : K 0 0 = J 0 0) :
    (∫⁻ ω, ‖h.value hN ω - h'.value hN ω‖ₑ ^ 2 ∂P) =
      ∑' n, squareMass μ t (K - J) n := by
  refine Eq.trans (lintegral_congr_ae ?_) ((h.sub h').variance_enorm hN)
  filter_upwards [h.value_sub h' hN] with ω hw
  simp only [hw,Pi.sub_apply,h₀,sub_self,sub_zero]

theorem norm_distance (h : SecondSeries μ t K) (h' : SecondSeries μ t J)
    (hN : SatisfiesMecke N P μ) (h₀ : K 0 0 = J 0 0) :
    eLpNorm (h.value hN - h'.value hN) 2 P =
      (∑' n, squareMass μ t (K - J) n) ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    ((h.measurable_value hN).sub (h'.measurable_value hN)).aestronglyMeasurable,
    ENNReal.toReal_ofNat,← h.distance h' hN h₀]
  simp only [Pi.sub_apply,ENNReal.rpow_two]

end SecondSeries
end NonlinearEW.Ordered
