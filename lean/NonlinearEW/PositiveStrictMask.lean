import NonlinearEW.PositiveStrictCost

/-!
# Error from dropping the auxiliary mask on the strict set

When all the auxiliary variables are below the indicated threshold,
each height increases by at most half the margin. The complement has
at most the sum of the exponential tails.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

def internal (n : ℕ) (t : ℝ) (u : Row) := eraseRow n (rest (lengths (n+1) t u))

@[fun_prop] theorem measurable_internal (n : ℕ) (t : ℝ) : Measurable (internal n t) := by
  unfold internal
  fun_prop

theorem lengths_inner (t : ℝ) (u : Row) {i : ℕ} (hi : i < n) :
    lengths (n+1) t u (i+1) = innerGap u i := by
  induction n generalizing t u i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (u 0) (rest u) (Nat.lt_of_succ_lt_succ hi)

theorem internal_eq (t : ℝ) (u : Row) {i : ℕ} (hi : i < n) :
    internal n t u i = innerGap u i := by
  rw [internal,eraseRow_apply,ite_eq_left hi]
  exact lengths_inner t u hi

theorem height_margin (hτ : 0 < τ) (hb : 0 ≤ b)
    {d E : ℝ} (hd : d ∈ Set.Ioc 0 1) (hE : 0 < E) (he : E ≤ exp (b/(2*τ))) :
    height τ d E ≤ vertical τ 1 d + b/2 := by
  have h₁ := Real.log_le_iff_le_exp hE |>.mpr he
  have h₂ : 0 ≤ vertical τ 1 d := mul_nonneg hτ.le
    (Real.log_nonneg ((one_le_div hd.1).mpr hd.2))
  have h₃ : τ * Real.log E ≤ b/2 := by
    refine (mul_le_mul_of_nonneg_left h₁ hτ.le).trans_eq ?_
    field_simp
  rw [height,mul_max_of_nonneg _ _ hτ.le]
  refine max_le (by rw [mul_zero]; positivity) ?_
  rw [Real.log_div hE.ne' hd.1.ne',vertical,Real.log_div one_ne_zero hd.1.ne',Real.log_one]
  linarith

theorem StrictAt.accept (h : StrictAt n τ M b δ v) (hτ : 0 < τ) (hb : 0 ≤ b)
    {E : Row} (hE : ∀ i < n, 0 < E i) (he : ∀ i < n, E i ≤ exp (b/(2*τ))) :
    freeIndicator n (heightRow τ δ E) (verticalRow τ M v) = 1 := by
  let w := push (0,vertical τ M (v 0))
    (zipRow (heightRow τ δ E) (rest (verticalRow τ M v)))
  have hw : 0 ≤ best n w := by
    apply le_best_iff.mpr
    intro s hs
    have hx (i : ℕ) (hi : i+1 < n+1) :
        (w (i+1)).1 ≤ (marginPath τ M 0 δ v (i+1)).1 + b/2 := by
      have hi' := Nat.lt_of_succ_lt_succ hi
      rw [marginPath_gap,sub_zero]
      exact height_margin hτ hb (h.upper hτ hb hi') (hE i hi') (he i hi')
    have hy (i : ℕ) (_ : i < n+1) :
        (marginPath τ M 0 δ v i).2 + 0 ≤ (w i).2 := by
      rw [marginPath_size,mul_zero,sub_zero,add_zero]
      cases i <;> exact le_rfl
    have hc := cost_compare hx hy s
    rw [ite_eq_left hs] at hc
    linarith [h.cost hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) (selected (n+1) s).card) hb]
  exact ite_eq_left hw

theorem marks_below_eq {a : ℝ} (ha : 0 ≤ a) :
    marks (Set.Iio a) = ENNReal.ofReal (1-exp (-a)) := by
  apply (ENNReal.add_left_inj (a := ENNReal.ofReal (exp (-a))) ENNReal.ofReal_ne_top).mp
  have h : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) (exp_pos _).le,sub_add_cancel,
    ENNReal.ofReal_one,← marks_tail ha,← Set.compl_Iio,measure_add_measure_compl measurableSet_Iio,
    marks_mass]

theorem strict_accept_mass (h : StrictAt n τ M b δ v) (hτ : 0 < τ) (hb : 0 ≤ b) :
    ENNReal.ofReal (1-(n:ℝ) * exp (-exp (b/(2*τ)))) ≤
      ∫⁻ E, freeIndicator n (heightRow τ δ E) (verticalRow τ M v) ∂rowLaw marks n := by
  let a := exp (b/(2*τ))
  have ha : 0 < a := exp_pos _
  have hle : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  have he : 1-(n:ℝ)*exp (-a) ≤ (1-exp (-a))^n := by
    simpa only [mul_neg,sub_eq_add_neg] using
      (one_add_mul_le_pow (show (-2:ℝ) ≤ -exp (-a) by linarith) n)
  let f := (Set.Iio a).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have hm : (∫⁻ z, f z ∂marks) = ENNReal.ofReal (1-exp (-a)) := by
    rw [show f = _ from rfl,lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul,
      marks_below_eq ha.le]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hle),← hm,← row_product n hf]
  apply lintegral_mono_ae
  filter_upwards [row_ae n marks_ae] with E hE
  by_cases he : ∀ i < n, E i < a
  · rw [h.accept hτ hb hE (fun i hi => (he i hi).le)]
    exact (prod_eq_one fun i hi => indicator_of_mem (show E i ∈ Set.Iio a from
      he i (mem_range.mp hi)) _).le
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  rw [prod_eq_zero (mem_range.mpr hi) (show f (E i) = 0 from
    indicator_of_notMem (show E i ∉ Set.Iio a from not_lt.mpr hi') _)]
  exact bot_le


theorem StrictAt.congr (h : StrictAt n τ M b δ v) {δ' v' : Row}
    (hδ : ∀ i < n, δ' i = δ i) (hv : ∀ i < n+1, v' i = v i) :
    StrictAt n τ M b δ' v' := by
  refine ⟨fun i hi => (hδ i hi).symm ▸ h.gaps i hi,
    fun i hi => (hv i hi).symm ▸ h.sizes i hi, le_best_iff.mpr ?_⟩
  intro s hs
  have he : ∀ i < n+1, marginPath τ M b δ' v' i = marginPath τ M b δ v i := by
    intro i hi
    apply Prod.ext
    · cases i with
      | zero => rfl
      | succ i => simp [hδ i (Nat.lt_of_succ_lt_succ hi)]
    · simp [hv i hi]
  rw [(path_prefix he s).2]
  exact le_best_iff.mp h.valid _ hs

theorem strict_chi (h : Strict n τ M b u v) (hτ : 0 < τ) (hb : 0 ≤ b) (t : ℝ) :
    1 - chi .free (n+1) τ M t u v ≤ n * exp (-exp (b/(2*τ))) := by
  rw [sub_le_comm,← ENNReal.ofReal_le_ofReal_iff (chi_nonneg _ _ _ _ _ _ _),free_chi]
  exact strict_accept_mass (h.congr (fun i hi => internal_eq t u hi) (fun _ _ => rfl)) hτ hb

end NonlinearEW.Positive
