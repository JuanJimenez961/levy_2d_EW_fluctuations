import NonlinearEW.PositiveGapEstimate

/-!
# Integration of the independent auxiliary heights

Only a first and a negative fractional exponential moment are needed
per gap. Their sum is finite uniformly in the stable index.
-/
open MeasureTheory Filter Finset Set Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem marks_ae : ∀ᵐ e ∂marks, 0 < e := by
  rw [marks, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with e he _
  exact he

theorem marks_rpow {p : ℝ} (hp : -1 < p) :
    (∫⁻ e, ENNReal.ofReal (e ^ p) ∂marks) = ENNReal.ofReal (Gamma (p+1)) := by
  have h : 0 < p+1 := by linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun e : ℝ => exp (-e) * e ^ (p+1-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with e (he : 0 < e)
    exact mul_nonneg (exp_pos _).le (rpow_nonneg he.le _)
  rw [marks, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), Real.Gamma_eq_integral h,
    ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent h) hn]
  simp only [Pi.mul_apply, add_sub_cancel_right, ENNReal.ofReal_mul (exp_pos _).le]

theorem marks_mass : marks univ = 1 := by
  simpa using marks_rpow (by norm_num : (-1:ℝ) < 0)

instance : IsProbabilityMeasure marks := ⟨marks_mass⟩

def auxFactor (q e : ℝ) := 1 + ENNReal.ofReal e + ENNReal.ofReal (e ^ (-q))

def auxConstant (q : ℝ) := 2 + Gamma (1-q)

@[fun_prop] theorem measurable_auxFactor (q : ℝ) : Measurable (auxFactor q) := by
  unfold auxFactor
  fun_prop

theorem auxConstant_ge {q : ℝ} (hq : q < 1) : 1 ≤ auxConstant q := by
  unfold auxConstant
  linarith [Real.Gamma_pos_of_pos (sub_pos.mpr hq)]

theorem auxFactor_integral {q : ℝ} (hq : q < 1) :
    (∫⁻ e, auxFactor q e ∂marks) = ENNReal.ofReal (auxConstant q) := by
  have h1 : (∫⁻ e, ENNReal.ofReal e ∂marks) = 1 := by
    simpa [show (1:ℝ)+1 = 2 by norm_num] using marks_rpow (by norm_num : (-1:ℝ) < 1)
  have h := marks_rpow (p := -q) (by linarith)
  rw [show -q + 1 = 1 - q by ring] at h
  unfold auxFactor auxConstant
  rw [lintegral_add_left (by fun_prop), lintegral_add_left measurable_const,
    lintegral_const, marks_mass, h1, h, ENNReal.ofReal_add (by norm_num) (Gamma_pos_of_pos
      (sub_pos.mpr hq)).le]
  norm_num

theorem real_prod_pow {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hf i (mem_insert_self i s))
      (prod_nonneg hs), ih hs]

theorem extra_stretch {e q : ℝ} (he : 0 < e) (_hq : 0 ≤ q) :
    ENNReal.ofReal (extra e ^ q * max 1 e) ≤ auxFactor q e := by
  unfold auxFactor extra
  rcases le_total e 1 with h | h
  · rw [max_eq_left h, max_eq_right ((one_le_inv₀ he).mpr h), mul_one, Real.inv_rpow he.le,
      ← Real.rpow_neg he.le]
    exact le_add_left le_rfl
  · rw [max_eq_right h, max_eq_left (inv_le_one_of_one_le₀ h), Real.one_rpow, one_mul]
    exact le_add_right (le_add_left le_rfl)

theorem stretch_factor {α e d : ℝ} (ha : 0 ≤ α) (hb : α ≤ 2) (he : 0 < e) (hd : 0 < d) :
    stretch d e ^ (α/2) ≤ max 1 e * (1 + d ^ (-(α/2))) := by
  have he' : e ^ (α/2) ≤ max 1 e := by
    rcases le_total e 1 with h | h
    · exact (Real.rpow_le_one he.le h (by positivity)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : α/2 ≤ 1)).trans
        (by rw [Real.rpow_one]; exact le_max_right _ _)
  unfold stretch
  rcases le_total (e/d) 1 with h | h
  · rw [max_eq_left h, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (le_add_of_nonneg_right (Real.rpow_nonneg hd.le _))
  · rw [max_eq_right h, Real.div_rpow he.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    exact mul_le_mul he' (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg hd.le _) (zero_le_one.trans (le_max_left _ _))

def gapProduct (e : Ends) (n j : ℕ) (δ E : Row) :=
  ∏ i ∈ retain e n j, stretch (δ i) (E i)

theorem gapProduct_one (e : Ends) (n j : ℕ) (δ E : Row) : 1 ≤ gapProduct e n j δ E :=
  one_le_prod₀ (fun _ _ => le_max_left _ _)

theorem aux_dominates {α q : ℝ} (ha : 0 ≤ α) (hb : α ≤ 2) (hq : 0 ≤ q)
    {n : ℕ} {δ E : Row} (hd : ∀ i ≤ n, 0 < δ i) (he : ∀ i ≤ n, 0 < E i)
    (e : Ends) (j : ℕ) :
    ENNReal.ofReal (overhead n (fun i => extra (E i)) ^ q * gapProduct e n j δ E ^ (α/2)) ≤
      (∏ i ∈ range (n+1), auxFactor q (E i)) * ∏ i ∈ retain e n j, gapFactor α (δ i) := by
  let S := retain e n j
  let R := Finset.range (n+1)
  have ex (i : ℕ) : 0 ≤ extra (E i) := zero_le_one.trans (le_max_left _ _)
  have hh (i : ℕ) : 0 ≤ stretch (δ i) (E i) := zero_le_one.trans (le_max_left _ _)
  have hg (i : ℕ) (hi : i ∈ S) : 0 ≤ (δ i) ^ (-(α/2)) :=
    Real.rpow_nonneg (hd i (mem_range_succ_iff.mp (retain_subset e n j hi))).le _
  have hl : gapProduct e n j δ E ^ (α/2) ≤
      (∏ i ∈ R, max 1 (E i)) * (∏ i ∈ S, (1 + (δ i) ^ (-(α/2)))) := by
    unfold gapProduct
    rw [real_prod_pow (fun i _ => hh i)]
    refine LE.le.trans (prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hh i) _)
      (g := fun i => max 1 (E i) * (1 + (δ i) ^ (-(α/2)))) ?_) ?_
    · intro i hi
      have h := mem_range_succ_iff.mp (retain_subset e n j hi)
      exact stretch_factor ha hb (he i h) (hd i h)
    · rw [Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le₀ (retain_subset _ _ _)
        (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _))
        (prod_nonneg (fun i hi => add_nonneg zero_le_one (hg i hi)))
  have hx : 0 ≤ overhead n (fun i => extra (E i)) := prod_nonneg (fun i _ => ex i)
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hx q))).trans
  rw [← mul_assoc, overhead, real_prod_pow (fun i _ => ex i)]
  change ENNReal.ofReal (((∏ i ∈ R, extra (E i) ^ q) * ∏ i ∈ R, max 1 (E i)) * _) ≤ _
  rw [← Finset.prod_mul_distrib]
  have hp (i : ℕ) (_ : i ∈ R) : 0 ≤ extra (E i) ^ q * max 1 (E i) :=
    mul_nonneg (Real.rpow_nonneg (ex _) _) (zero_le_one.trans (le_max_left _ _))
  rw [ENNReal.ofReal_mul (prod_nonneg hp), ENNReal.ofReal_prod_of_nonneg hp,
    ENNReal.ofReal_prod_of_nonneg (fun i hi => add_nonneg zero_le_one (hg i hi))]
  refine mul_le_mul' (prod_le_prod (fun i hi =>
    extra_stretch (he i (mem_range_succ_iff.mp hi)) hq)) (le_of_eq ?_)
  exact prod_congr rfl fun i hi => by
    rw [ENNReal.ofReal_add zero_le_one (hg i hi), ENNReal.ofReal_one]
    rfl

end NonlinearEW.Positive
