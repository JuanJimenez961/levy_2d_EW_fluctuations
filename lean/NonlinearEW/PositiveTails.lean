import NonlinearEW.PositiveCoefficients

/-! # Geometric tails, the exact radius, and the differentiated series -/
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
namespace NonlinearEW.Positive

/-- Uniform tail estimate including any fixed polynomial weight.
Using `(n+1)^p` also controls all smaller powers. -/
def GeometricTails (a : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ p : ℕ, ∃ q ∈ Ioo (0:ℝ) 1, ∃ K > (0:ℝ), ∀ z ∈ Icc 0 R,
    Summable (fun n : ℕ => ((n : ℝ)+1)^p * (a n * z^n)) ∧
    ∀ N : ℕ, (∑' n : ℕ, (((n+N : ℕ) : ℝ)+1)^p * (a (n+N) * z^(n+N))) ≤ K * q^N

private theorem weighted_bound (p : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ M > (0:ℝ), ∀ n : ℕ, ((n : ℝ)+1)^p * r^n ≤ M := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one p
    (show ‖r‖ < 1 by rw [norm_of_nonneg hr.1.le]; exact hr.2)
  let S := ∑' n : ℕ, (n : ℝ)^p * r^n
  have hr' := hr.1
  refine ⟨|S| / r + 1, by positivity, fun n => ?_⟩
  have h : ((n+1 : ℕ) : ℝ)^p * r^(n+1) ≤ S :=
    hs.le_tsum (n+1) (fun _ _ => by positivity)
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc] at h
  exact ((le_div_iff₀ hr').mpr (h.trans (le_abs_self _))).trans (le_add_of_nonneg_right zero_le_one)

theorem geometric_of_series {a : ℕ → ℝ} {R w : ℝ} (hR : 0 ≤ R) (hw : R < w)
    (ha : ∀ n, 0 ≤ a n) (hs : Summable (fun n => a n * w ^ n)) :
    GeometricTails a R := by
  intro p
  have hw' := hR.trans_lt hw
  obtain ⟨q, hq, hq'⟩ := exists_between ((div_lt_one hw').mpr hw)
  have hq₀ := (div_nonneg hR hw'.le).trans_lt hq
  have hwq := (div_lt_iff₀ hw').mp hq
  obtain ⟨r, hr, hr'⟩ := exists_between ((div_lt_one (mul_pos hq₀ hw')).mpr hwq)
  have hr₀ := (div_nonneg hR (mul_pos hq₀ hw').le).trans_lt hr
  have hwqr := (div_lt_iff₀ (mul_pos hq₀ hw')).mp hr
  obtain ⟨M, hM, hm⟩ := weighted_bound p ⟨hr₀, hr'⟩
  let S := ∑' n, a n * w^n
  let L := M * (|S|+1)
  have hL : 0 < L := by unfold L; positivity
  have h1 := sub_pos.mpr hq'
  refine ⟨q, ⟨hq₀,hq'⟩, L * (1-q)⁻¹, by positivity, fun z hz => ?_⟩
  have hn (n : ℕ) : 0 ≤ ((n : ℝ)+1)^p * (a n * z^n) :=
    mul_nonneg (by positivity) (mul_nonneg (ha _) (pow_nonneg hz.1 _))
  have hbound (n : ℕ) : ((n : ℝ)+1)^p * (a n * z^n) ≤ L * q^n := by
    have hb : a n * w^n ≤ |S|+1 := by
      have h := hs.le_tsum n (fun i _ => mul_nonneg (ha i) (pow_nonneg hw'.le _))
      exact h.trans ((le_abs_self S).trans (le_add_of_nonneg_right zero_le_one))
    calc
      _ ≤ ((n : ℝ)+1)^p * (a n * (r * (q*w))^n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hz.1 (hz.2.trans hwqr.le) _) (ha n)) (by positivity)
      _ = (((n : ℝ)+1)^p * r^n) * (a n * w^n) * q^n := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hm n) hb (mul_nonneg (ha _) (pow_nonneg hw'.le _)) hM.le)
        (pow_nonneg hq₀.le _)
  have hg := hasSum_geometric_of_lt_one hq₀.le hq'
  have hsum := Summable.of_nonneg_of_le hn hbound (hg.mul_left L).summable
  refine ⟨hsum, fun N => ?_⟩
  have ht := (summable_nat_add_iff N).mpr hsum
  have hgeo := (hg.mul_left L).mul_right (q^N)
  rw [← hgeo.tsum_eq]
  refine ht.tsum_le_tsum ?_ hgeo.summable
  intro n
  simpa only [pow_add, mul_assoc] using hbound (n+N)

theorem polynomial_tails {R : ℝ} (hR : R ∈ Ico 0 radius) :
    GeometricTails d R ∧ GeometricTails dFixed R := by
  obtain ⟨w, hw, hw'⟩ := exists_between hR.2
  have h : w ∈ Ioo 0 radius := ⟨hR.1.trans_lt hw, hw'⟩
  exact ⟨geometric_of_series hR.1 hw d_nonneg (free_series h).summable,
    geometric_of_series hR.1 hw dFixed_nonneg (fixed_series h).summable⟩

theorem free_series_closed {z : ℝ} (hz : z ∈ Ico 0 radius) :
    HasSum (fun n : ℕ => d n * z ^ n) (C z) := by
  rcases hz.1.eq_or_lt with e | h
  · subst z
    rw [C_zero]
    have h0 : (fun n : ℕ => d n * (0:ℝ)^n) = (fun _ => 0) := by
      funext n
      cases n <;> simp
    rw [h0]
    exact hasSum_zero
  exact free_series ⟨h,hz.2⟩

theorem fixed_series_closed {z : ℝ} (hz : z ∈ Ico 0 radius) :
    HasSum (fun n : ℕ => dFixed n * z ^ n) (U z) := by
  rcases hz.1.eq_or_lt with e | h
  · subst z
    rw [U_zero]
    have h0 : (fun n : ℕ => dFixed n * (0:ℝ)^n) = (fun n => if n = 0 then 1 else 0) := by
      funext n
      cases n <;> simp
    rw [h0]
    exact hasSum_ite_eq _ _
  exact fixed_series ⟨h,hz.2⟩

private theorem radius_of_blowup {a : ℕ → ℝ} {F : ℝ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hs : ∀ w ∈ Ico 0 radius, HasSum (fun k => a k * w^k) (F w))
    (ht : Tendsto F (𝓝[<] radius) atTop) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun k => a k * z^k) ↔ z < radius := by
  refine ⟨fun h => ?_, fun h => (hs z ⟨hz,h⟩).summable⟩
  by_contra! h'
  obtain ⟨w, hw, hbig⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT radius_pos)).and
    (ht.eventually (eventually_gt_atTop (∑' k, a k * z^k)))).exists
  have hw' := hs w ⟨hw.1.le,hw.2⟩
  change (∑' k, a k * z^k) < F w at hbig
  rw [← hw'.tsum_eq] at hbig
  exact hbig.not_ge (hw'.summable.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le (hw.2.le.trans h') k) (ha k)) h)

theorem free_summable_iff {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun n : ℕ => d n * z^n) ↔ z < radius :=
  radius_of_blowup d_nonneg (fun _ hw => free_series_closed hw) tendsto_C_radius hz

theorem fixed_summable_iff {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun n : ℕ => dFixed n * z^n) ↔ z < radius :=
  radius_of_blowup dFixed_nonneg (fun _ hw => fixed_series_closed hw)
    (tendsto_exp_atTop.comp tendsto_A_radius) hz

theorem density_series {z : ℝ} (hz : z ∈ Ico 0 radius) :
    HasSum (fun n : ℕ => d (n+1) * z^n) (density z) := by
  rcases hz.1.eq_or_lt with e | h
  · subst z
    rw [density_zero]
    have h0 : (fun n : ℕ => d (n+1) * (0:ℝ)^n) = (fun n => if n = 0 then 1 else 0) := by
      funext n
      cases n <;> simp
    rw [h0]
    exact hasSum_ite_eq _ _
  have hs := (hasSum_nat_add_iff' 1).mpr (free_series_closed hz)
  have h' := hs.mul_right z⁻¹
  simp only [Finset.sum_range_one, d_zero, zero_mul, sub_zero, pow_succ,
    mul_assoc, mul_inv_cancel₀ h.ne', mul_one] at h'
  rw [density, ite_eq_right h.ne', div_eq_mul_inv]
  exact h'

theorem density_lower {z : ℝ} (hz : z ∈ Ico 0 radius) : 1 + 2*z ≤ density z := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun i _ => mul_nonneg (d_nonneg _) (pow_nonneg hz.1 _)) (density_series hz)
  simpa [Finset.sum_range_succ] using h

/-- Lemma 3.1 with both series, the ODE and polynomially weighted tails. -/
theorem series {z : ℝ} (hz : z ∈ Ioo 0 radius) :
    HasSum (fun k : ℕ => d k * z^k) (A z * exp (A z)) ∧
    HasSum (fun k : ℕ => dFixed k * z^k) (exp (A z)) ∧
    z * deriv A z = A z * exp (A z) ∧ GeometricTails d z ∧ GeometricTails dFixed z := by
  refine ⟨free_series hz, fixed_series hz, ?_, polynomial_tails ⟨hz.1.le,hz.2⟩⟩
  rw [(hasDerivAt_A hz).deriv, mul_div_cancel₀ _ hz.1.ne']
  rfl

end NonlinearEW.Positive
