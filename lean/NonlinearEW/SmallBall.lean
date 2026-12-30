import NonlinearEW.Flat

/-!
# From log-concavity of a distribution function to escape

The estimates also hold for laws with atoms. We bound a slightly larger
half-open interval before passing to the closed interval in the statement.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {r s m : ℝ}


def CDF (P : Measure Ω) (Y : Ω → ℝ) (x : ℝ) := P.real {ω | Y ω ≤ x}

/-- Concavity of `log F` on the part where `F` is positive, in secant form. -/
def LogCDF (P : Measure Ω) (Y : Ω → ℝ) : Prop :=
  ∀ u v w : ℝ, u < v → v < w → 0 < CDF P Y u →
    (v-u)*(Real.log (CDF P Y w) - Real.log (CDF P Y v)) ≤
    (w-v)*(Real.log (CDF P Y v) - Real.log (CDF P Y u))

theorem cdf_mono (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) :
    Monotone (CDF P Y) := fun _ _ h => measureReal_mono fun _ he => le_trans he h

theorem left_tail (hi : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) (hs : 0 ≤ s) :
    (∫ ω, |Y ω| ∂P) / 2 - s ≤ ∫ x in Ioi (0 : ℝ), CDF P Y (-s-x) := by
  have hp : Integrable (fun ω => max (-Y ω-s) 0) P :=
    (hi.neg.sub (integrable_const s)).pos_part
  calc
    _ = ∫ ω, ((|Y ω|-Y ω)/2 - s) ∂P := by
      rw [integral_sub (show Integrable (fun ω => (|Y ω|-Y ω)/2) P from
        (hi.abs.sub hi).div_const _) (integrable_const s),
        integral_div, integral_sub hi.abs hi, h0, integral_const]
      simp
    _ ≤ ∫ ω, max (-Y ω-s) 0 ∂P := by
      refine integral_mono (((hi.abs.sub hi).div_const _).sub (integrable_const _)) hp ?_
      intro ω
      dsimp only
      rcases le_total 0 (Y ω) with h|h
      · rw [abs_of_nonneg h]
        linarith [le_max_right (-Y ω-s) 0]
      · rw [abs_of_nonpos h]
        linarith [le_max_left (-Y ω-s) 0]
    _ = _ := by
      rw [hp.integral_eq_integral_meas_le (ae_of_all _ fun ω => le_max_right _ _)]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      unfold CDF
      apply congrArg (Measure.real P)
      ext ω
      simp only [mem_ofPred_eq, le_max_iff, not_le.mpr (mem_Ioi.mp hx), or_false]
      constructor <;> intro h <;> linarith

private theorem exp_bound (h : LogCDF P Y) (hs : 0 < s) (x : ℝ) (hx : 0 < x) :
    CDF P Y (-s-x) ≤ Real.exp (-((Real.log (CDF P Y s) - Real.log (CDF P Y (-s))) /
        (2*s)) * x) := by
  by_cases hc : 0 < CDF P Y (-s-x)
  · apply (Real.log_le_iff_le_exp hc).mp
    have hb := h (-s-x) (-s) s (by linarith) (by linarith) hc
    have hn := Real.log_nonpos (show 0 ≤ CDF P Y (-s) from measureReal_nonneg)
      (show CDF P Y (-s) ≤ 1 from measureReal_le_one)
    rw [← neg_div, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*s)).mpr
    nlinarith
  · exact le_trans (le_of_not_gt hc) (Real.exp_pos _).le

private theorem cdf_positive (hi : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0) (hs : 0 < s)
    (hm : s < (∫ ω, |Y ω| ∂P) / 2) : 0 < CDF P Y (-s) := by
  by_contra hn
  have hz : (∫ x in Ioi (0 : ℝ), CDF P Y (-s-x)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (cdf_mono P Y (sub_le_self _ (mem_Ioi.mp hx).le)).trans (le_of_not_gt hn)
  linarith [left_tail hi h0 hs.le]

theorem cdf_difference (hi : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0)
    (h : LogCDF P Y) (hs : 0 < s) (hm : s < (∫ ω, |Y ω| ∂P) / 2) :
    CDF P Y s - CDF P Y (-s) ≤ 2*s / ((∫ ω, |Y ω| ∂P) / 2 - s) := by
  have hl := cdf_positive hi h0 hs hm
  by_cases hp : CDF P Y (-s) < CDF P Y s
  · have hu := hl.trans hp
    let d := (Real.log (CDF P Y s) - Real.log (CDF P Y (-s))) / (2*s)
    have hd : 0 < d := div_pos (sub_pos.mpr (Real.log_lt_log hl hp)) (by positivity)
    have hd' : (∫ ω, |Y ω| ∂P) / 2 - s ≤ 1/d := by
      apply (left_tail hi h0 hs.le).trans
      calc
        _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-d * x) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
            (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) _) ?_
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
          exact exp_bound h hs x hx
        _ = _ := by rw [integral_exp_mul_Ioi (neg_neg_of_pos hd)]; simp
    have hlo : CDF P Y s - CDF P Y (-s) ≤ 2*s*d := by
      have he := Real.add_one_le_exp (Real.log (CDF P Y (-s)) - Real.log (CDF P Y s))
      rw [Real.exp_sub, Real.exp_log hl, Real.exp_log hu, le_div_iff₀ hu] at he
      have he' := mul_le_mul_of_nonneg_left
        (show CDF P Y s ≤ 1 from measureReal_le_one) (sub_nonneg.mpr (Real.log_le_log hl hp.le))
      unfold d
      rw [mul_div_cancel₀ _ (by positivity : 2*s ≠ 0)]
      linarith
    apply hlo.trans
    rw [le_div_iff₀ (sub_pos.mpr hm), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show d * _ ≤ 1 from by
      rw [mul_comm]; exact (le_div_iff₀ hd).mp hd') (by positivity : 0 ≤ 2*s)).trans_eq
        (mul_one _)
  · exact (sub_nonpos.mpr (le_of_not_gt hp)).trans
      (div_nonneg (by positivity) (sub_nonneg.mpr hm.le))

/-- The small-ball estimate in Lemma 8.1, for any centered law with log-concave CDF. -/
theorem small_ball (hi : Integrable Y P) (h0 : ∫ ω, Y ω ∂P = 0)
    (h : LogCDF P Y) (hr : 0 < r) (hm : r < (∫ ω, |Y ω| ∂P) / 2) :
    P.real {ω | |Y ω| ≤ r} ≤ 2*r / ((∫ ω, |Y ω| ∂P) / 2 - r) := by
  let m := (∫ ω, |Y ω| ∂P) / 2
  have ht : Tendsto (fun s => 2*s / (m-s)) (𝓝[>] r) (𝓝 (2*r / (m-r))) :=
    ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).div
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)) (sub_pos.mpr hm).ne')
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)] with s hs hs'
  have e : r < s := hs
  apply le_trans _ (cdf_difference hi h0 h (hr.trans e) hs')
  have hsub : {ω | Y ω ≤ -s} ⊆ {ω | Y ω ≤ s} := fun ω hf =>
    le_trans (show Y ω ≤ -s from hf) (by linarith : -s ≤ s)
  unfold CDF
  have hd : Disjoint {ω | |Y ω| ≤ r} {ω | Y ω ≤ -s} := by
    rw [Set.disjoint_left]
    intro ω hω
    exact not_le.mpr ((neg_lt_neg e).trans_le (abs_le.mp (show |Y ω| ≤ r from hω)).1)
  rw [le_sub_iff_add_le, ← measureReal_union₀
    (nullMeasurableSet_le hi.aemeasurable aemeasurable_const) hd.aedisjoint]
  exact measureReal_mono (union_subset
    (fun _ h => (abs_le.mp h).2.trans e.le) hsub)

theorem escape {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → ℝ}
    (hi : ∀ i, Integrable (X i) (P i)) (h0 : ∀ i, ∫ ω, X i ω ∂P i = 0)
    (hl : ∀ i, LogCDF (P i) (X i))
    (hm : Tendsto (fun i => ∫ ω, |X i ω| ∂P i) l atTop) (hr : 0 < r) :
    Tendsto (fun i => (P i).real {ω | |X i ω| ≤ r}) l (𝓝 0) := by
  have ht := (hm.atTop_div_const (by norm_num : (0:ℝ) < 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    ((tendsto_const_nhds (x := 2*r)).div_atTop (show
      Tendsto (fun i => (∫ ω, |X i ω| ∂P i)/2-r) l atTop from
        tendsto_atTop.2 fun b => (ht.eventually (eventually_ge_atTop (b+r))).mono
          fun _ hi => le_sub_iff_add_le.mpr hi))
  filter_upwards [ht.eventually (eventually_gt_atTop r)] with i him
  exact small_ball (hi i) (h0 i) (hl i) hr him

end NonlinearEW.Concentration
