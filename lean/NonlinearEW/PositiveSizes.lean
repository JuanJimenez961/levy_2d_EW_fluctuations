import NonlinearEW.PositiveAuxiliary

/-!
# Size integration on the violating region

The first size carries the constraint on the product. Integrating this
size above its threshold gains the factor `(α-1-q)⁻¹`. A power of the
threshold inequality then separates all other size and gap integrals.
-/
open MeasureTheory Filter Real Set Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

/-- The intensity multiplied by the jump size, truncated at `M`. -/
def sizes (α K M : ℝ) :=
  (volume.restrict (Ioc 0 M)).withDensity (fun v => ENNReal.ofReal (K * v ^ (-α)))

instance (α K M : ℝ) : SigmaFinite (sizes α K M) := by unfold sizes; infer_instance

theorem sizes_ae (α K M : ℝ) : ∀ᵐ v ∂sizes α K M, v ∈ Ioc 0 M := by
  rw [sizes,ae_withDensity_iff (by fun_prop)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv _
  exact hv

theorem sizes_integral {α K M : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, F v ∂sizes α K M) =
      ∫⁻ v in Ioc 0 M, ENNReal.ofReal (K * v ^ (-α)) * F v :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF

theorem sizes_power {α K M p : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hp : α-1 < p) :
    (∫⁻ v, ENNReal.ofReal (v ^ p) ∂sizes α K M) =
      ENNReal.ofReal (K * M ^ (p-α+1) / (p-α+1)) := by
  rw [sizes_integral (by fun_prop)]
  have he : (fun v : ℝ => ENNReal.ofReal (K * v ^ (-α)) * ENNReal.ofReal (v ^ p))
      =ᵐ[volume.restrict (Ioc 0 M)] (fun v => ENNReal.ofReal K * ENNReal.ofReal (v ^ (p-α))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h := hv.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK, mul_assoc,
      ← Real.rpow_add h, neg_add_eq_sub]
  rw [lintegral_congr_ae he, lintegral_const_mul _ (by fun_prop),
    lintegral_rpow_zero hM (by linarith), ← ENNReal.ofReal_mul hK, mul_div_assoc]

theorem sizes_half {α K M : ℝ} (ha : α < 2) (hK : 0 ≤ K) (hM : 0 < M) :
    (∫⁻ v, ENNReal.ofReal (v ^ (α/2)) ∂sizes α K M) =
      ENNReal.ofReal (K * M ^ ((2-α)/2) * (2/(2-α))) := by
  rw [sizes_power hK hM (by linarith), show α/2-α+1 = (2-α)/2 by ring]
  congr 1
  have ht := sub_pos.mpr ha
  field_simp

theorem lintegral_rpow_infty {p t : ℝ} (hp : p < -1) (ht : 0 < t) :
    (∫⁻ v in Ioi t, ENNReal.ofReal (v ^ p)) =
      ENNReal.ofReal (t ^ (p+1) / (-(p+1))) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi t)] (fun v => v ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact Real.rpow_nonneg (ht.trans hv).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hp ht) hn,
    integral_Ioi_rpow_of_lt hp ht, div_neg, neg_div]

def excess (B q x : ℝ) := if B < x then ENNReal.ofReal (x ^ q) else 0

@[fun_prop] theorem measurable_excess {X : Type} [MeasurableSpace X]
    {B q x : X → ℝ} (hB : Measurable B) (hq : Measurable q) (hx : Measurable x) :
    Measurable fun a => excess (B a) (q a) (x a) := by
  exact Measurable.ite (measurableSet_lt hB hx) (by fun_prop) measurable_const

theorem sizes_excess_raw {α q M B K D : ℝ} (ha : 1+q < α)
    (hK : 0 ≤ K) (hB : 0 < B) (hD : 0 < D) :
    (∫⁻ v, excess B q (v*D) ∂sizes α K M) ≤
      ENNReal.ofReal (K/(α-1-q) * B ^ (1+q-α) * D ^ (α-1)) := by
  have ht := div_pos hB hD
  have hp : q-α < -1 := by linarith
  rw [sizes_integral (by fun_prop)]
  have hr : (fun v => ENNReal.ofReal (K * v ^ (-α)) * excess B q (v*D))
      =ᵐ[volume.restrict (Ioc 0 M)]
        ((Ioi (B/D)).indicator (fun v => ENNReal.ofReal (K*D^q) * ENNReal.ofReal (v ^ (q-α)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h := hv.1
    simp only [Set.indicator, Set.mem_Ioi, div_lt_iff₀ hD, excess]
    split
    · rw [Real.mul_rpow h.le hD.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.rpow_add h]
      congr 1
      ring
    · exact mul_zero _
  rw [lintegral_congr_ae hr, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict
    measurableSet_Ioi]
  refine (lintegral_mono_set Set.inter_subset_left).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_rpow_infty hp ht,
    ← ENNReal.ofReal_mul (by positivity), Real.div_rpow hB.le hD.le,
    show q-α+1 = 1+q-α by ring, show -(1+q-α) = α-1-q by ring]
  apply le_of_eq
  congr 1
  have he : D ^ q = D ^ (α-1) * D ^ (1+q-α) := by
    rw [← Real.rpow_add hD, show α-1+(1+q-α) = q by ring]
  rw [he]
  have hq : 0 < α-1-q := by linarith
  field_simp

theorem sizes_excess {α q M B K D : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hK : 0 ≤ K) (hM : 0 < M) (hB : 0 < B) (hD : 0 < D) :
    (∫⁻ v, excess B q (v*D) ∂sizes α K M) ≤
      ENNReal.ofReal (K/(α-1-q) * B ^ (1+q-α) * (M/B) ^ ((2-α)/2) * D ^ (α/2)) := by
  by_cases h : B ≤ M*D
  · refine (sizes_excess_raw ha hK hB hD).trans (ENNReal.ofReal_le_ofReal ?_)
    have hq : 0 < α-1-q := by linarith
    have hm : 1 ≤ M/B * D := by rw [div_mul_eq_mul_div]; exact (one_le_div hB).mpr h
    have h1 := Real.one_le_rpow hm (show 0 ≤ (2-α)/2 by linarith)
    apply (le_mul_of_one_le_right (by positivity) h1).trans
    rw [Real.mul_rpow (by positivity : 0 ≤ M/B) hD.le]
    have he : D ^ (α/2) = D ^ (α-1) * D ^ ((2-α)/2) := by
      rw [← Real.rpow_add hD, show α-1+(2-α)/2 = α/2 by ring]
    rw [he]
    exact le_of_eq (by ring)
  · have he : (fun v => excess B q (v*D)) =ᵐ[sizes α K M] (fun _ => 0) := by
      filter_upwards [sizes_ae α K M] with v hv
      exact ite_eq_right (not_lt_of_ge ((mul_le_mul_of_nonneg_right hv.2 hD.le).trans (le_of_not_ge h)))
    rw [lintegral_congr_ae he,lintegral_zero]
    exact bot_le


def sizeScale (n : ℕ) (α q K M : ℝ) :=
  (K * M ^ (1+q-α)) ^ n * (2/(2-α)) ^ (n-1) / (α-1-q)

theorem sizeScale_nonneg (n : ℕ) {α q K M : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hK : 0 ≤ K) (hM : 0 < M) : 0 ≤ sizeScale n α q K M := by
  have he : 0 < α-1-q := by linarith
  have hτ := sub_pos.mpr hb
  unfold sizeScale
  positivity

theorem rpow_power (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (p : ℝ) :
    (M^n) ^ p = (M^p) ^ n := by
  rw [← Real.rpow_natCast_mul hM, mul_comm, Real.rpow_mul_natCast hM]

theorem sizeScale_id (n : ℕ) {α q K M : ℝ} (hM : 0 < M) :
    K/(α-1-q) * (M^(n+1)) ^ (1+q-α) * (M/M^(n+1)) ^ ((2-α)/2) *
      (K * M ^ ((2-α)/2) * (2/(2-α))) ^ n = sizeScale (n+1) α q K M := by
  rw [sizeScale, Nat.add_sub_cancel, rpow_power _ hM.le, Real.div_rpow hM.le (by positivity),
    rpow_power _ hM.le, pow_succ (M ^ ((2-α)/2))]
  simp only [mul_pow, pow_succ]
  field_simp

@[fun_prop] theorem measurable_totalProduct {X : Type} [MeasurableSpace X] (e : Ends) (n j : ℕ)
    {δ v E : X → Row} (hd : Measurable δ) (hv : Measurable v) (he : Measurable E) :
    Measurable fun a => totalProduct e n j (δ a) (v a) (E a) := by
  unfold totalProduct stretch
  exact (Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).comp hv).mul
    (Finset.measurable_fun_prod _ fun i _ => measurable_const.max
      (((measurable_pi_apply i).comp he).div ((measurable_pi_apply i).comp hd)))

theorem sizes_excess_row_aux {α q K M D : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hK : 0 ≤ K) (hM : 0 < M) (hD : 0 < D) (n : ℕ) :
    (∫⁻ v, excess (M^(n+1)) q ((∏ i ∈ range (n+1), v i)*D) ∂rowLaw (sizes α K M) (n+1)) ≤
      ENNReal.ofReal (sizeScale (n+1) α q K M) * ENNReal.ofReal (D^(α/2)) := by
  let B := M ^ (n+1)
  let C := K/(α-1-q) * B ^ (1+q-α) * (M/B) ^ ((2-α)/2)
  have he : 0 < α-1-q := by linarith
  have ht := sub_pos.mpr hb
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hm : Measurable (fun p : Row => ∏ i ∈ range (n+1), p i) :=
    Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply i
  have hf : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ (α/2))) := by fun_prop
  have hP : Measurable (fun p : Row => ∏ i ∈ range n, ENNReal.ofReal ((p i) ^ (α/2))) :=
    Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  rw [row_swap n (by fun_prop)]
  calc
    _ ≤ ∫⁻ v, (ENNReal.ofReal C * ENNReal.ofReal (D ^ (α/2))) *
        (∏ i ∈ range n, ENNReal.ofReal ((v i) ^ (α/2))) ∂rowLaw (sizes α K M) n := by
      refine lintegral_mono_ae ?_
      filter_upwards [row_ae n (sizes_ae α K M)] with v hv
      have hp (i : ℕ) (hi : i ∈ range n) : 0 < v i := (hv i (mem_range.mp hi)).1
      have h' := prod_pos hp
      simp only [prod_range_succ', push_zero, show ∀ x i, push x v (i+1) = v i from fun _ _ => rfl]
      simp_rw [mul_assoc, mul_left_comm (∏ i ∈ range n, v i)]
      refine (sizes_excess ha hb hK hM hB (mul_pos h' hD)).trans (le_of_eq ?_)
      change ENNReal.ofReal (C * ((∏ i ∈ range n, v i) * D) ^ (α/2)) = _
      rw [Real.mul_rpow h'.le hD.le, real_prod_pow (fun i hi => (hp i hi).le),
        ENNReal.ofReal_mul hC, ENNReal.ofReal_mul' (Real.rpow_nonneg hD.le _),
        ENNReal.ofReal_prod_of_nonneg (fun i hi => Real.rpow_nonneg (hp i hi).le _)]
      ac_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hP, row_product _ hf, sizes_half hb hK hM,
        ← ENNReal.ofReal_pow (by positivity), mul_right_comm, ← ENNReal.ofReal_mul hC,
        ← sizeScale_id n hM]


theorem sizes_excess_row {α q K M : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hK : 0 ≤ K) (hM : 0 < M) {n : ℕ} (hn : 0 < n)
    (e : Ends) (j : ℕ) (δ E : Row) :
    (∫⁻ v, excess (M^n) q (totalProduct e n j δ v E) ∂rowLaw (sizes α K M) n) ≤
      ENNReal.ofReal (sizeScale n α q K M) * ENNReal.ofReal (gapProduct e n j δ E ^ (α/2)) := by
  cases n with
  | zero => omega
  | succ n =>
    exact sizes_excess_row_aux ha hb hK hM
      (zero_lt_one.trans_le (gapProduct_one e (n+1) j δ E)) n

end NonlinearEW.Positive
