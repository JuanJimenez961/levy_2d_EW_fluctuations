import NonlinearEW.OrderedUniformPower

/-!
# Moment bounds for positive averages

A weighted power inequality handles arbitrary s-finite parameter
measures. The normalization by a deterministic envelope also covers
its zero set.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} [SFinite μ] {P : Measure Ω} [SFinite P]
  {F : X → Ω → ℝ≥0∞} {f : X → ℝ≥0∞} {r : ℝ} {B : ℝ≥0∞}

omit [SFinite μ] in
lemma lintegral_power (hf : Measurable f) (hr : 1 < r) :
    (∫⁻ x, f x ∂μ) ^ r ≤ (∫⁻ x, f x ^ r ∂μ) * (μ univ)^(r-1) := by
  have hr₀ := zero_lt_one.trans hr
  have h := lintegral_rpow_le_rpow_lintegral_mul (μ:=μ) hf zero_lt_one hr
  simp only [ENNReal.rpow_one] at h
  refine (ENNReal.rpow_le_rpow h hr₀.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    one_div_mul_cancel hr₀.ne',ENNReal.rpow_one,show (1-1/r)*r = r-1 by field_simp]

theorem moment_average (hF : Measurable (uncurry F)) (hr : 1 < r)
    (hb : ∀ x, (∫⁻ ω, F x ω ^ r ∂P) ≤ B) :
    (∫⁻ ω, (∫⁻ x, F x ω ∂μ) ^ r ∂P) ≤ B * (μ univ)^r := by
  have hm : Measurable (fun ω => ∫⁻ x, F x ω ^ r ∂μ) :=
    Measurable.lintegral_prod_left' (hF.pow_const r)
  have hs : (∫⁻ ω, ∫⁻ x, F x ω ^ r ∂μ ∂P) ≤ B * μ univ := by
    rw [lintegral_lintegral_swap (f:=fun ω x => F x ω ^ r)
      ((hF.comp measurable_swap).pow_const r).aemeasurable,← lintegral_const]
    exact lintegral_mono hb
  refine le_trans (lintegral_mono fun ω =>
    lintegral_power (f:=fun x => F x ω)
      (hF.comp (measurable_id.prodMk measurable_const)) hr) ?_
  rw [lintegral_mul_const _ hm]
  refine (mul_le_mul' hs le_rfl).trans (le_of_eq ?_)
  rw [mul_assoc]
  refine congrArg (B * ·) ?_
  simpa only [ENNReal.rpow_one,show 1+(r-1)=r by ring] using
    (ENNReal.rpow_add_of_nonneg (x:=μ univ) 1 (r-1) zero_le_one (sub_nonneg.mpr hr.le)).symm

omit [SFinite P] in
lemma normalize_enorm {H : Ω → ℝ≥0∞} {u : ℝ≥0∞} (hH : Measurable H) (hu : u ≠ ∞)
    (hr : 0 < r) (hb : (∫⁻ ω, H ω ^ r ∂P) ≤ B * u^r) :
    (∀ᵐ ω ∂P, H ω = u * (H ω / u)) ∧ (∫⁻ ω, (H ω / u) ^ r ∂P) ≤ B := by
  by_cases hz : u = 0
  · rw [hz,ENNReal.zero_rpow_of_pos hr,mul_zero] at hb
    have he := (lintegral_eq_zero_iff (hH.pow_const r)).mp (le_zero_iff.mp hb)
    have hh : ∀ᵐ ω ∂P, H ω = 0 := by
      filter_upwards [he] with ω hω
      exact ((ENNReal.rpow_eq_zero_iff.mp hω).resolve_right
        (fun e => (lt_asymm hr e.2))).1
    refine ⟨hh.mono (fun ω hω => by rw [hω,ENNReal.zero_div,mul_zero]),?_⟩
    refine le_trans (lintegral_mono_ae (g:=fun _ => 0) ?_) (by simp)
    filter_upwards [hh] with ω hω
    simp only [hω,ENNReal.zero_div,ENNReal.zero_rpow_of_pos hr,le_refl]
  · refine ⟨ae_of_all _ fun ω => (ENNReal.mul_div_cancel hz hu).symm,?_⟩
    have hp := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz) hr.le).ne'
    have ht := ENNReal.rpow_ne_top_of_nonneg hr.le hu
    rw [← ENNReal.mul_le_mul_iff_left hp ht,← lintegral_mul_const' _ _ ht]
    simpa only [← ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.div_mul_cancel hz hu] using hb

theorem moment_integral (hF : Measurable (uncurry F)) (hf : Measurable f)
    (ht : ∀ x, f x ≠ ∞) (hr : 1 < r) (hb : ∀ x, (∫⁻ ω, F x ω ^ r ∂P) ≤ B * f x ^ r) :
    (∫⁻ ω, (∫⁻ x, F x ω ∂μ) ^ r ∂P) ≤ B * (∫⁻ x, f x ∂μ) ^ r := by
  let G := fun x ω => F x ω / f x
  have hg : Measurable (uncurry G) := hF.div (hf.comp measurable_fst)
  have h (x : X) := normalize_enorm (H:=F x)
    (hF.comp (measurable_const.prodMk measurable_id)) (ht x) (zero_lt_one.trans hr) (hb x)
  have he : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, F x ω = f x * G x ω :=
    (Measure.ae_ae_comm (p:=fun x ω => F x ω = f x * G x ω)
      (measurableSet_eq_fun hF ((hf.comp measurable_fst).mul hg))).mp
        (ae_of_all _ fun x => (h x).1)
  rw [← withDensity_univ f]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (moment_average (μ:=μ.withDensity f) hg hr (fun x => (h x).2))
  filter_upwards [he] with ω hω
  have hm : Measurable (fun x => G x ω) :=
    hg.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hm]
  exact congrArg (fun z : ℝ≥0∞ => z^r) (lintegral_congr_ae hω)

end NonlinearEW.Ordered
