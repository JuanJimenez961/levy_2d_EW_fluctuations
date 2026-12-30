import NonlinearEW.PAMLarge

/-! Comparison for nested Borel sets of marks, including unbounded sets. -/
open MeasureTheory ProbabilityTheory StablePAM Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Band
open White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a : ℝ} {I J : Set ℝ}

def marks (β : ℝ) (I : Set ℝ) : ℝ → ℝ≥0∞ :=
  I.indicator fun z => ENNReal.ofReal (β*z)

def drift (α β : ℝ) (I : Set ℝ) := β * ∫ z in I, z ∂levyMeasure α

def value (α β : ℝ) (I : Set ℝ) (n : Measure (Atom (Space 2))) (q : SpaceTime 2) :=
  (sol heat (marks β I) 0 Profile.flat.val (drift α β I) n q).toReal

theorem marks_meas (β : ℝ) (hi : MeasurableSet I) : Measurable (marks β I) :=
  (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (β*z)).indicator hi

theorem finite_first (hα : 1 < α) (ha : 0 < a) (hs : I ⊆ Ioi a) :
    IntegrableOn (fun z => z) I (levyMeasure α) := by
  suffices h : IntegrableOn (fun z => z) (Ioi a) (levyMeasure α) from h.mono_set hs
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← lintegral_indicator measurableSet_Ioi]
  have he : (Ioi a).indicator (fun z => ‖z‖ₑ) = weightTop 1 a := by
    funext z
    by_cases hz : z ∈ Ioi a
    · simp [hz,weightTop,Real.eNorm_eq_ofReal_abs,abs_of_pos (ha.trans hz)]
    · simp [hz,weightTop]
  rw [he,lintegral_weightTop hα zero_le_one ha]
  exact ENNReal.ofReal_lt_top

theorem drift_nn (hβ : 0 ≤ β) (ha : 0 < a) (hi : MeasurableSet I) (hs : I ⊆ Ioi a)
    (α : ℝ) : 0 ≤ drift α β I :=
  mul_nonneg hβ (integral_nonneg_of_ae ((ae_restrict_mem hi).mono
    fun _ h => (ha.trans (hs h)).le))

theorem total_marks (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hi : MeasurableSet I)
    (hs : I ⊆ Ioi a) : ∫⁻ z, marks β I z ∂levyMeasure α = ENNReal.ofReal (drift α β I) := by
  rw [marks, lintegral_indicator hi, drift, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal ((finite_first hα ha hs).const_mul β)
    ((ae_restrict_mem hi).mono fun _ h => mul_nonneg hβ (ha.trans (hs h)).le)).symm

set_option maxHeartbeats 700000 in
theorem mean (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hi : MeasurableSet I) (hs : I ⊆ Ioi a)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    Integrable (fun ω => value α β I (N ω) q) P ∧
    (∫ ω, value α β I (N ω) q ∂P) = 1 := by
  let f := fun ω => sol heat (marks β I) 0 Profile.flat.val (drift α β I) (N ω) q
  have h' := (measurable_sol_kernel heat (marks β I) 0 Profile.flat.val (isTransitionDensity_heat (d:=2)).measurable
      (marks_meas β hi) Profile.flat.heatFlow.measurable (drift α β I) N).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (q,ω))
  have hm : Measurable f := h'
  have he : (∫⁻ ω, f ω ∂P) = 1 :=
    lintegral_sol heat (marks β I) 0 Profile.flat.val hN isTransitionDensity_heat (marks_meas β hi) Profile.flat.heatFlow
      (drift_nn hβ ha hi hs _) (total_marks hα hβ ha hi hs) q hq
  have hf : (∫⁻ ω, f ω ∂P) ≠ ∞ := by rw [he]; exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf, ?_⟩
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm hf)).trans
    (by rw [he, ENNReal.toReal_one])

omit [IsProbabilityMeasure P] in
private theorem equal_mean_diff {X Y : Ω → ℝ} (hx : Integrable X P) (hy : Integrable Y P)
    (h : (∫ ω, X ω ∂P) = ∫ ω, Y ω ∂P) :
    (∫ ω, |Y ω - X ω| ∂P) = 2 * ∫ ω, max (X ω - Y ω) 0 ∂P := by
  have he : (fun ω => |Y ω - X ω|) =
      fun ω => (Y ω - X ω) + 2 * max (X ω - Y ω) 0 := by
    funext ω
    rcases le_total (X ω) (Y ω) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hi : Integrable (fun ω => Y ω - X ω) P := hy.sub hx
  have hi' : Integrable (fun ω => 2 * max (X ω - Y ω) 0) P := (hx.sub hy).pos_part.const_mul 2
  rw [he,integral_add hi hi',
      integral_sub hy hx, h, sub_self, zero_add, integral_const_mul]

/-- Equation (2.3), with the exponential comparison before linearization. -/
theorem nested_error (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hi : MeasurableSet I)
    (hj : MeasurableSet J) (hij : I ⊆ J) (hs : J ⊆ Ioi a)
    (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    (∫ ω, |value α β J (N ω) q - value α β I (N ω) q| ∂P) =
      2 * (∫ ω, max (value α β I (N ω) q - value α β J (N ω) q) 0 ∂P) ∧
    2 * (∫ ω, max (value α β I (N ω) q - value α β J (N ω) q) 0 ∂P) ≤
      2 * (1 - Real.exp (-(drift α β (J \ I) * q.1))) ∧
    2 * (1 - Real.exp (-(drift α β (J \ I) * q.1))) ≤ 2 * q.1 * drift α β (J \ I) := by
  obtain ⟨hx, ex⟩ := mean hN hα hβ ha hi (hij.trans hs) q hq
  obtain ⟨hy, ey⟩ := mean hN hα hβ ha hj hs q hq
  refine ⟨equal_mean_diff hx hy (ex.trans ey.symm), ?_, ?_⟩
  · let c := drift α β (J \ I)
    have hc : 0 ≤ c := drift_nn hβ ha (hj.diff hi) (sdiff_subset.trans hs) _
    have he : drift α β J - drift α β I = c := by
      unfold c drift
      rw [setIntegral_sdiff hi (finite_first hα ha hs) hij,mul_sub]
    have hw : marks β I ≤ marks β J := fun z =>
      indicator_le_indicator_of_subset hij (fun _ => zero_le) z
    have hfin := ae_sol_lt_top heat _ 0 _ hN isTransitionDensity_heat (marks_meas β hj)
      Profile.flat.heatFlow (drift_nn hβ ha hj hs _) (total_marks hα hβ ha hj hs) q hq
      (Profile.flat.finite q hq)
    let r := Real.exp (-(c*q.1))
    have hr : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hq))
    have hf : (∫ ω, max (value α β I (N ω) q - value α β J (N ω) q) 0 ∂P) ≤
        ∫ ω, (1-r) * value α β I (N ω) q ∂P := by
      refine integral_mono_ae (hx.sub hy).pos_part (hx.const_mul _) ?_
      filter_upwards [hfin] with ω hω
      have hk := ENNReal.toReal_mono hω.ne
        (sol_ge heat 0 Profile.flat.val hw (drift α β I) (drift α β J) (N ω) q)
      rw [he,sub_zero,ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hk
      change r * value α β I (N ω) q ≤ value α β J (N ω) q at hk
      exact max_le (by linarith) (mul_nonneg (sub_nonneg.mpr hr) ENNReal.toReal_nonneg)
    rw [integral_const_mul,ex,mul_one] at hf
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  · linarith [Real.add_one_le_exp (-(drift α β (J \ I) * q.1))]

end NonlinearEW.Band
