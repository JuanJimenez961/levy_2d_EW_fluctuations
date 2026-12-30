import NonlinearEW.PositiveCutoff

/-!
# Integrating the signed cutoff error

The same product estimate works in all three endpoint conventions.
The sum over possible locations of the omitted gap has at most
`n+1` terms. The size constraint and the auxiliary heights are then
integrated in that order.
-/
open MeasureTheory Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def badEnvelope (e : Ends) (n j : ℕ) (M q : ℝ) (δ v E : Row) :=
  ENNReal.ofReal ((((n : ℝ)+1) * overhead n (fun i => extra (E i))) ^ q) *
    excess (M^n) q (totalProduct e n j δ v E)

theorem extra_one (n : ℕ) (E : Row) : 1 ≤ overhead n (fun i => extra (E i)) :=
  one_le_prod₀ (fun _ _ => le_max_left _ _)

theorem badWeight_le {τ M t q : ℝ} (hτ : 0 < τ) (hM : 1 ≤ M) (ht : 0 < t) (hq : 0 ≤ q)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n)
    {u v E : Row} (hu : descending n t u) (hv : ∀ i < n, 0 < v i)
    (he : ∀ i ≤ n, 0 < E i) (e : Ends) :
    badWeight e n τ M t q J u v E ≤
      ∑ j ∈ choices e n, badEnvelope e n j M q (lengths n t u) v E := by
  unfold badWeight
  split
  next hd =>
    let δ := lengths n t u
    have hm := zero_lt_one.trans_le hM
    have hδ := lengths_pos ht hu
    obtain ⟨j,hj⟩ := rightChoice_exists e n (coords n τ M δ v E)
    apply le_trans _ (single_le_sum (fun _ _ => bot_le) hj.1)
    have hy := product_violation hτ hm hn hδ hv he hj hd
    have hY := (one_le_pow₀ hM (n := n)).trans hy.le
    have hX := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ (n:ℝ)+1 by simp) (extra_one n E)
    rw [badEnvelope,excess,ite_eq_left hy,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hX) _),
      ← Real.mul_rpow (zero_le_one.trans hX) (zero_le_one.trans hY)]
    apply ENNReal.ofReal_le_ofReal
    unfold ratio
    split
    next h =>
      subst e
      have hle := product_bridge hτ hM hn hδ hv he hj hd hJ
      rw [span_lengths] at hle
      exact Real.rpow_le_rpow (mul_pos ht
        (Cover.traversal_pos hm (coords_cover hτ hm hδ hv he) _)).le hle hq
    next =>
      exact Real.rpow_le_rpow zero_le_one (one_le_mul_of_one_le_of_one_le hX hY) hq
  next => exact bot_le

def badScale (n : ℕ) (α q K M : ℝ) :=
  ((n:ℝ)+1) ^ q * sizeScale n α q K M

def gapSum (e : Ends) (n : ℕ) (α : ℝ) (δ : Row) :=
  ∑ j ∈ choices e n, ∏ i ∈ retain e n j, gapFactor α (δ i)

theorem badScale_nonneg (n : ℕ) {α q K M : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hK : 0 ≤ K) (hM : 0 < M) : 0 ≤ badScale n α q K M :=
  mul_nonneg (by positivity) (sizeScale_nonneg n ha hb hK hM)

theorem bad_envelope_sizes {α K M q : ℝ} (ha : 1+q < α) (hb : α < 2) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    {δ E : Row} (hd : ∀ i ≤ n, 0 < δ i) (he : ∀ i ≤ n, 0 < E i)
    (e : Ends) (j : ℕ) :
    (∫⁻ v, badEnvelope e n j M q δ v E ∂rowLaw (sizes α K M) n) ≤
      ENNReal.ofReal (badScale n α q K M) *
        (∏ i ∈ range (n+1), auxFactor q (E i)) * ∏ i ∈ retain e n j, gapFactor α (δ i) := by
  have hx := zero_le_one.trans (extra_one n E)
  unfold badEnvelope
  rw [lintegral_const_mul _ (by fun_prop)]
  refine (mul_le_mul' le_rfl (sizes_excess_row ha hb hK hM hn e j δ E)).trans ?_
  rw [Real.mul_rpow (by positivity) hx, ENNReal.ofReal_mul (by positivity), badScale,
    ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal _ * _),
    mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
  exact mul_le_mul' le_rfl (aux_dominates (by linarith) hb.le hq hd he e j)

theorem bad_sizes {α K M q t : ℝ} (ha : 1+q < α) (hb : α < 2) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n)
    {u E : Row} (hu : descending n t u) (he : ∀ i ≤ n, 0 < E i)
    (e : Ends) :
    (∫⁻ v, badWeight e n (2-α) M t q J u v E ∂rowLaw (sizes α K M) n) ≤
      ENNReal.ofReal (badScale n α q K M) *
        (∏ i ∈ range (n+1), auxFactor q (E i)) * gapSum e n α (lengths n t u) := by
  have ht' := sub_pos.mpr hb
  calc
    _ ≤ ∫⁻ v, ∑ j ∈ choices e n, badEnvelope e n j M q (lengths n t u) v E
        ∂rowLaw (sizes α K M) n := by
      apply lintegral_mono_ae
      filter_upwards [row_ae _ (sizes_ae _ _ _)] with v hv
      exact badWeight_le ht' hM ht hq hn hJ hu (fun i hi => (hv i hi).1) he e
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (by intros; unfold badEnvelope; fun_prop), gapSum,mul_sum]
      exact sum_le_sum fun j _ => bad_envelope_sizes ha hb hq hK (zero_lt_one.trans_le hM)
        hn (lengths_pos ht hu) he e j

theorem bad_auxiliary {α K M q t : ℝ} (ha : 1+q < α) (hb : α < 2) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n)
    {u : Row} (hu : descending n t u) (e : Ends) :
    (∫⁻ v, ∫⁻ E, badWeight e n (2-α) M t q J u v E ∂rowLaw marks (n+1)
      ∂rowLaw (sizes α K M) n) ≤
      ENNReal.ofReal (badScale n α q K M) *
        ENNReal.ofReal (auxConstant q) ^ (n+1) * gapSum e n α (lengths n t u) := by
  have hm : Measurable (fun E : Row => ∏ i ∈ range (n+1), auxFactor q (E i)) :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_auxFactor q).comp (measurable_pi_apply i)
  rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold Function.uncurry; fun_prop)]
  calc
    _ ≤ ∫⁻ E, ENNReal.ofReal (badScale n α q K M) *
        (∏ i ∈ range (n+1), auxFactor q (E i)) * gapSum e n α (lengths n t u)
        ∂rowLaw marks (n+1) := by
      apply lintegral_mono_ae
      filter_upwards [row_ae _ marks_ae] with E he
      exact bad_sizes ha hb hq hK hM ht hn hJ hu (fun i hi => he i (Nat.lt_succ_of_le hi)) e
    _ = _ := by
      rw [lintegral_mul_const _ (by exact measurable_const.mul hm), lintegral_const_mul _ hm,
        row_product _ (measurable_auxFactor q), auxFactor_integral (by linarith)]


theorem choice_card (e : Ends) (n : ℕ) : (choices e n).card ≤ n + 1 := by
  cases e <;> simp [choices]

theorem gapSum_bound {α t T : ℝ} (ha : 1 < α) (hb : α < 2) (ht : 0 < t) (hT : t ≤ T)
    {n : ℕ} (hn : 0 < n) (e : Ends) :
    (∫⁻ u, gapSum e n α (lengths n t u) ∂times n t) ≤
      ENNReal.ofReal ((n:ℝ)+1) * (ENNReal.ofReal (freeTime e T) *
        ENNReal.ofReal ((3*T+2)/(2-α)) ^ gapCount e n) := by
  have hm (j : ℕ) : Measurable (fun u => ∏ i ∈ retain e n j, gapFactor α (lengths n t u i)) :=
    Finset.measurable_fun_prod _ fun i _ => by fun_prop
  rw [show ENNReal.ofReal ((n:ℝ)+1) = ((n+1:ℕ):ℝ≥0∞) by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℕ]
  unfold gapSum
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  exact (sum_le_card_nsmul _ _ _ fun j hj => retained_gap_bound hn hj hT
    (ht.trans_le hT) ha hb).trans (nsmul_le_nsmul_left bot_le (choice_card _ _))

def badIntegral (e : Ends) (n : ℕ) (α K M t q : ℝ) (J : Finset ℕ) :=
  ∫⁻ u, ∫⁻ v, ∫⁻ E, badWeight e n (2-α) M t q J u v E ∂rowLaw marks (n+1)
    ∂rowLaw (sizes α K M) n ∂times n t

def rawBound (e : Ends) (n : ℕ) (α K M T q : ℝ) :=
  badScale n α q K M * auxConstant q ^ (n+1) *
    (((n:ℝ)+1) * (freeTime e T * ((3*T+2)/(2-α)) ^ gapCount e n))

theorem bad_bound_raw {α K M t T q : ℝ} (ha : 1+q < α) (hb : α < 2) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (ht : 0 < t) (hT : t ≤ T)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n) (e : Ends) :
    badIntegral e n α K M t q J ≤ ENNReal.ofReal (rawBound e n α K M T q) := by
  have hT' := ht.trans_le hT
  have hf : 0 ≤ freeTime e T := by unfold freeTime; split <;> positivity
  have hx := zero_le_one.trans (auxConstant_ge (q := q) (by linarith))
  have hτ := sub_pos.mpr hb
  have hs := badScale_nonneg n ha hb hK (zero_lt_one.trans_le hM)
  have hm : Measurable (fun u => gapSum e n α (lengths n t u)) :=
    Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_prod _ fun i _ => by fun_prop
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (badScale n α q K M) * ENNReal.ofReal (auxConstant q) ^ (n+1) *
        gapSum e n α (lengths n t u) ∂times n t := by
      apply lintegral_mono_ae
      filter_upwards [times_ae n t] with u hu
      exact bad_auxiliary ha hb hq hK hM ht hn hJ hu e
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm, rawBound, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hs, ENNReal.ofReal_pow hx, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hf, ENNReal.ofReal_pow (by positivity)]
      exact mul_le_mul' le_rfl (gapSum_bound (by linarith) hb ht hT hn e)

end NonlinearEW.Positive
