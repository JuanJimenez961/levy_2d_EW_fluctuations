import NonlinearEW.PositiveCutBlocks

/-!
# Charging a long span to individual gaps

A gap of length d receives the fraction min(1,d/r). When the span is
at least r these charges add to at least one. Integrating the charge
against the logarithmic gap measure costs exactly 1 + log(T/r),
independently of the order.
-/
open MeasureTheory Function Finset Real Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def charge (r d : ℝ) : ℝ≥0∞ := min 1 (ENNReal.ofReal (d/r))

@[fun_prop] theorem measurable_charge (r : ℝ) : Measurable (charge r) := by
  unfold charge
  fun_prop

theorem charge_sum {r : ℝ} (hr : 0 < r) {n : ℕ} {δ : Row}
    (hd : ∀ i < n, 0 ≤ δ i) (hs : r ≤ ∑ i ∈ range n, δ i) :
    1 ≤ ∑ i ∈ range n, charge r (δ i) := by
  by_cases h : ∃ i < n, r ≤ δ i
  · obtain ⟨i,hi,hi'⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun i => charge r (δ i))
      (fun _ _ => bot_le) (mem_range.mpr hi))
    exact le_min le_rfl (ENNReal.one_le_ofReal.mpr ((one_le_div hr).mpr hi'))
  push Not at h
  have he (i : ℕ) (hi : i ∈ range n) : charge r (δ i) = ENNReal.ofReal (δ i/r) :=
    min_eq_right (ENNReal.ofReal_le_one.mpr ((div_le_one hr).mpr (h i (mem_range.mp hi)).le))
  rw [sum_congr rfl he,← ENNReal.ofReal_sum_of_nonneg
    (fun _ hi => div_nonneg (hd _ (mem_range.mp hi)) hr.le),← Finset.sum_div]
  exact ENNReal.one_le_ofReal.mpr ((one_le_div hr).mpr hs)

theorem reciprocal_between {r T : ℝ} (hr : 0 < r) (hT : r ≤ T) :
    (∫⁻ d in Ioc r T, ENNReal.ofReal (d:ℝ)⁻¹) = ENNReal.ofReal (log (T/r)) := by
  have hi : IntervalIntegrable (fun d : ℝ => d⁻¹) volume r T :=
    intervalIntegral.intervalIntegrable_inv (f := id)
      (by rw [uIcc_of_le hT]; exact fun d hd => (hr.trans_le hd.1).ne') continuousOn_id
  have hn : 0 ≤ᵐ[volume.restrict (Ioc r T)] (fun d => d⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    exact inv_nonneg.mpr (hr.trans hd.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi) hn,
    ← intervalIntegral.integral_of_le hT,integral_inv_of_pos hr (hr.trans_le hT)]

theorem charge_integral {r T : ℝ} (hr : 0 < r) (hT : r ≤ T) :
    (∫⁻ d in Ioo 0 T, charge r d * ENNReal.ofReal d⁻¹) = ENNReal.ofReal (1 + log (T/r)) := by
  have hs : (∫⁻ d in Ioc 0 r, charge r d * ENNReal.ofReal d⁻¹) = 1 := by
    calc
      _ = ∫⁻ _d in Ioc 0 r, ENNReal.ofReal r⁻¹ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
        rw [charge,min_eq_right (ENNReal.ofReal_le_one.mpr ((div_le_one hr).mpr hd.2)),
          ← ENNReal.ofReal_mul (div_nonneg hd.1.le hr.le)]
        have := hd.1
        congr 1
        field_simp
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]
  have hl : (∫⁻ d in Ioc r T, charge r d * ENNReal.ofReal d⁻¹) = ENNReal.ofReal (log (T/r)) := by
    refine Eq.trans ?_ (reciprocal_between hr hT)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    rw [charge,min_eq_left (ENNReal.one_le_ofReal.mpr ((one_le_div hr).mpr hd.1.le)),one_mul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← Set.Ioc_union_Ioc_eq_Ioc hr.le hT,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),hs,hl,
    ENNReal.ofReal_add zero_le_one (log_nonneg ((one_le_div hr).mpr hT)),ENNReal.ofReal_one]

theorem charge_box {n j : ℕ} (hj : j ≤ n) {r T : ℝ} (hr : 0 < r) (hT : r ≤ T)
    {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ δ, charge r (δ j) * ENNReal.ofReal (δ j)⁻¹ * F (eraseRow j δ) ∂box (n+1) T) =
      ENNReal.ofReal (1 + log (T/r)) * ∫⁻ δ, F δ ∂box n T := by
  rw [box,box,row_insert hj (by fun_prop)]
  simp_rw [insertRow_at,erase_insertRow,lintegral_const_mul _ hF]
  rw [lintegral_mul_const _ (by fun_prop),charge_integral hr hT]

def oldVisit (n : ℕ) (t r : ℝ) (u : Row) := ∃ i < n, u i ≤ t-r

theorem measurable_oldVisit (n : ℕ) (t r : ℝ) : MeasurableSet {u | oldVisit n t r u} := by
  simp only [oldVisit,ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hi : i < n
  · simp only [hi,true_and]
    exact measurableSet_le (measurable_pi_apply i) measurable_const
  simp [hi]

theorem lengths_prefix {n i : ℕ} (hi : i < n) (t : ℝ) (u : Row) :
    (∑ k ∈ range (i+1), lengths n t u k) = t - u i := by
  induction i generalizing n t u with
  | zero => cases n with
    | zero => omega
    | succ n => simp [lengths]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ',lengths,push_zero]
      change (∑ k ∈ range (i+1), lengths n (u 0) (rest u) k) + _ = _
      rw [ih (Nat.lt_of_succ_lt_succ hi)]
      unfold rest
      ring

theorem oldVisit_charge {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {u : Row} (hu : descending n t u) (hv : oldVisit n t r u) :
    1 ≤ ∑ j ∈ range n, charge r (eraseRow n (lengths n t u) j) := by
  obtain ⟨i,hi,hv⟩ := hv
  have hd := lengths_pos ht hu
  have he (j : ℕ) (hj : j ∈ range n) :
      charge r (eraseRow n (lengths n t u) j) = charge r (lengths n t u j) := by
    rw [eraseRow_apply,ite_eq_left (mem_range.mp hj)]
  rw [sum_congr rfl he]
  refine charge_sum hr (fun j hj => (hd j hj.le).le) ?_
  have hl : r ≤ ∑ j ∈ range (i+1), lengths n t u j := by
    rw [lengths_prefix hi]
    linarith
  exact hl.trans (sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun j hj _ => (hd j (mem_range.mp hj).le).le))

end NonlinearEW.Positive
