import NonlinearEW.PositiveCandidate

/-!
# Joining two blocks at their smallest gap

The cost of the best nonempty subset of a concatenation is the minimum
of the two one-sided costs and the crossing cost. Its tail respects
stochastic order on the interval from zero to the joining height.
-/
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def combine (b v w : ℝ) := min v (min w (v + w - b))

theorem combine_comm (b v w : ℝ) : combine b v w = combine b w v := by
  rw [combine, combine, add_comm v w, min_left_comm]

theorem le_combine {u b v w : ℝ} : u ≤ combine b v w ↔ u ≤ v ∧ u ≤ w ∧ b + u ≤ v + w := by
  simp only [combine, le_min_iff, le_sub_iff_add_le, add_comm u b]

def hit (u v : ℝ) : ℝ≥0∞ := if u ≤ v then 1 else 0

theorem lintegral_hit (m : Measure ℝ) (u : ℝ) : ∫⁻ v, hit u v ∂m = m (Ici u) := by
  simpa only [Set.indicator, Pi.one_apply, hit, mem_Ici] using
    (lintegral_indicator_one (μ := m) (measurableSet_Ici (a := u)))

theorem measurable_hit (u : ℝ) : Measurable (hit u) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

def cross (b u : ℝ) (m n : Measure ℝ) :=
  ∫⁻ v, ∫⁻ w, hit u (combine b v w) ∂n ∂m

theorem cross_comm (b u : ℝ) (m n : Measure ℝ) [SFinite m] [SFinite n] :
    cross b u m n = cross b u n m := by
  have hm : Measurable (fun p : ℝ × ℝ => hit u (combine b p.1 p.2)) := by
    apply (measurable_hit u).comp
    unfold combine
    fun_prop
  unfold cross
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [combine_comm b]

theorem hit_cross (b u v : ℝ) (n : Measure ℝ) :
    ∫⁻ w, hit u (combine b v w) ∂n =
      if u ≤ v then n (Ici (max u (b + u - v))) else 0 := by
  by_cases h : u ≤ v
  · rw [ite_eq_left h, ← lintegral_hit]
    refine lintegral_congr fun w => ?_
    simp only [hit, le_combine, h, true_and, max_le_iff, sub_le_iff_le_add, add_comm w v]
  · simp [hit, le_combine, h]

theorem cross_mono_right {b u : ℝ} (hu : u ∈ Icc 0 b) (m : Measure ℝ)
    {n n' : Measure ℝ} (hn : ∀ x ∈ Icc 0 b, n (Ici x) ≤ n' (Ici x)) :
    cross b u m n ≤ cross b u m n' := by
  apply lintegral_mono
  intro v
  simp only [hit_cross]
  split
  · exact hn _ ⟨hu.1.trans (le_max_left _ _), max_le hu.2 (by linarith)⟩
  · exact le_rfl

theorem cross_mono {b u : ℝ} (hu : u ∈ Icc 0 b)
    {m m' n n' : Measure ℝ} [SFinite m] [SFinite m'] [SFinite n']
    (hm : ∀ x ∈ Icc 0 b, m (Ici x) ≤ m' (Ici x))
    (hn : ∀ x ∈ Icc 0 b, n (Ici x) ≤ n' (Ici x)) :
    cross b u m n ≤ cross b u m' n' := by
  apply (cross_mono_right hu m hn).trans
  rw [cross_comm b u m n', cross_comm b u m' n']
  exact cross_mono_right hu n' hm

/-- A comparison measure with tail `c * exp (d * (b - u))` below `b`.
Its atom at `b` represents all costs at least `b`. -/
def cap (b c d : ℝ) : Measure ℝ := ENNReal.ofReal c • Measure.dirac b +
  (volume.restrict (Iic b)).withDensity (fun v => ENNReal.ofReal (c * d * exp (d * (b - v))))

instance cap_sfinite (b c d : ℝ) : SFinite (cap b c d) := by unfold cap; infer_instance

private theorem exp_interval {b u c d : ℝ} (hu : u ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∫⁻ v in Icc u b, ENNReal.ofReal (c * d * exp (d * (b - v)))) =
      ENNReal.ofReal (c * exp (d * (b - u)) - c) := by
  have hcont : Continuous (fun v : ℝ => c * d * exp (d * (b - v))) := by fun_prop
  have hv : ∀ v ∈ uIcc u b, HasDerivAt (fun x => -c * exp (d * (b - x)))
      (c * d * exp (d * (b - v))) v := by
    intro v _
    convert! (((hasDerivAt_id' v).const_sub b).const_mul d).exp.const_mul (-c) using 1
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
    (Eventually.of_forall fun x => show 0 ≤ c * d * exp (d * (b - x)) by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hcont.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, exp_zero]
  congr 1
  ring

theorem cap_tail {b u c d : ℝ} (hu : u ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cap b c d (Ici u) = ENNReal.ofReal (c * exp (d * (b - u))) := by
  rw [cap, add_apply, smul_apply, Measure.dirac_apply,
    Set.indicator_of_mem (show b ∈ Ici u from hu), Pi.one_apply, smul_eq_mul, mul_one,
    withDensity_apply _ measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic, exp_interval hu hc hd]
  have h : 0 ≤ c * exp (d * (b - u)) - c := sub_nonneg.mpr
    (le_mul_of_one_le_right hc (one_le_exp_iff.mpr (mul_nonneg hd (sub_nonneg.mpr hu))))
  rw [← ENNReal.ofReal_add hc h, add_sub_cancel]

theorem cap_cross {b u c d : ℝ} (hu : u ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cross b u (cap b c d) (cap b c d) =
      ENNReal.ofReal (c ^ 2 * exp (d * (b - u)) * (1 + d * (b - u))) := by
  have hmeas : Measurable (fun x => cap b c d (Ici x)) :=
    Antitone.measurable (fun _ _ h => measure_mono (Ici_subset_Ici.mpr h))
  have hmf : Measurable (fun v => if u ≤ v then
      cap b c d (Ici (max u (b + u - v))) else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (hmeas.comp (by fun_prop)) measurable_const
  unfold cross
  simp_rw [hit_cross]
  conv_lhs =>
    arg 1
    rw [cap]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, ite_eq_left hu, add_sub_cancel_left, max_self, cap_tail hu hc hd,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmf]
  have hlin : (∫⁻ v in Iic b, ((fun w => ENNReal.ofReal (c * d * exp (d * (b - w)))) *
      fun w => if u ≤ w then cap b c d (Ici (max u (b + u - w))) else 0) v) =
      ENNReal.ofReal (c ^ 2 * d * exp (d * (b - u))) * ENNReal.ofReal (b - u) := by
    rw [← Real.volume_Icc, ← setLIntegral_const, ← Ici_inter_Iic,
      ← Measure.restrict_restrict measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    refine setLIntegral_congr_fun measurableSet_Iic fun v (hv : v ≤ b) => ?_
    rw [Pi.mul_apply]
    by_cases hv' : u ≤ v
    · rw [Set.indicator_of_mem (show v ∈ Ici u from hv'), ite_eq_left hv',
        max_eq_right (by linarith : u ≤ b + u - v), cap_tail (by linarith) hc hd,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show d * (b - (b + u - v)) = d * (v - u) by ring,
        show d * (b - u) = d * (b - v) + d * (v - u) by ring, exp_add]
      ring
    · rw [Set.indicator_of_notMem (show v ∉ Ici u from hv'), ite_eq_right hv', mul_zero]
  rw [hlin, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hu))]
  congr 1
  ring

theorem candidate_cross {z b u : ℝ} (hz : z ∈ Ioo 0 radius) (hb : 0 ≤ b) (hu : u ≤ b) :
    cross b u (cap b (C (tilt z b)) (U (tilt z b))) (cap b (C (tilt z b)) (U (tilt z b))) =
    ENNReal.ofReal (collision z b u) :=
  cap_cross hu (C_pos (tilt_mem hz hb)).le (U_pos _).le

end NonlinearEW.Positive
