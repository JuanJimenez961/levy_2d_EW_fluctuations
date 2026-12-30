import NonlinearEW.PositiveTraversal

/-!
# Logarithmic coordinates for the cutoff

The rows `δ`, `v`, and `E` are the successive time gaps, jump sizes
and independent unit exponential marks. The terminal entry has weight
zero. At a zero logarithmic height the estimates remain valid.
-/
open Finset Real
noncomputable section
namespace NonlinearEW.Positive

def height (τ d e : ℝ) := τ * max 0 (log (e / d))
def vertical (τ M v : ℝ) := τ * log (M / v)
def stretch (d e : ℝ) := max 1 (e / d)
def extra (e : ℝ) := max 1 e⁻¹

def coords (n : ℕ) (τ M : ℝ) (δ v E : Row) : Path :=
  fun i => (height τ (δ i) (E i), if i < n then vertical τ M (v i) else 0)

def retain (e : Ends) (n j : ℕ) : Finset ℕ := match e with
  | .free => (range n).erase 0
  | .point => range n
  | .bridge => (range (n+1)).erase j

def choices (e : Ends) (n : ℕ) : Finset ℕ := if e = .bridge then range (n+1) else {0}

def rightChoice (e : Ends) (n : ℕ) (p : Path) (j : ℕ) :=
  j ∈ choices e n ∧ (e = .bridge → leastGap n p = (p j).1)

theorem rightChoice_exists (e : Ends) (n : ℕ) (p : Path) : ∃ j, rightChoice e n p j := by
  by_cases h : e = .bridge
  · obtain ⟨j,hj,he⟩ := leastGap_attained n p
    exact ⟨j,by simp [choices,h,hj],fun _ => he⟩
  exact ⟨0,by simp [choices,h],fun h' => (h h').elim⟩

theorem retain_subset (e : Ends) (n j : ℕ) : retain e n j ⊆ range (n+1) := by
  cases e with
  | free => exact (erase_subset _ _).trans (range_mono (Nat.le_succ n))
  | point => exact range_mono (Nat.le_succ n)
  | bridge => exact erase_subset _ _

theorem score_retained {n j : ℕ} (hn : 0 < n) {e : Ends} {p : Path} (h : rightChoice e n p j) :
    score e n p (range n) =
      (∑ i ∈ range n, (p i).2) - ∑ i ∈ retain e n j, (p i).1 := by
  rw [score_full, sum_sub_distrib]
  cases e with
  | free =>
    have he : incoming n p (bits (range n)) = (p 0).1 := by
      cases n with
      | zero => omega
      | succ n => rw [bits_range_succ, incoming, push_zero, ite_eq_left rfl]
    rw [retain, sum_erase_eq_sub (mem_range.mpr hn)]
    simp only [he]
    ring
  | point => simp [retain]
  | bridge =>
    have hj : j ∈ range (n+1) := by simpa [choices] using h.1
    rw [retain, sum_erase_eq_sub hj, sum_range_succ]
    simp only [h.2 rfl]
    ring

theorem stretch_exp {τ d e : ℝ} (hτ : 0 < τ) (hd : 0 < d) (he : 0 < e) :
    exp (height τ d e / τ) = stretch d e := by
  rw [height, mul_div_cancel_left₀ _ hτ.ne', exp_monotone.map_max, exp_zero, exp_log (div_pos he hd)]
  rfl

theorem vertical_exp {τ M v : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hv : 0 < v) :
    exp (-vertical τ M v / τ) = v / M := by
  rw [vertical, neg_div, mul_div_cancel_left₀ _ hτ.ne', exp_neg, exp_log (div_pos hM hv), inv_div]

theorem coords_above {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (M : ℝ) (δ v E : Row) :
    above (n+1) 0 (coords n τ M δ v E) :=
  above_iff.mpr (fun _ _ => mul_nonneg hτ (le_max_left _ _))

theorem coords_cover {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    {n : ℕ} {δ v E : Row} (hd : ∀ i ≤ n, 0 < δ i)
    (hv : ∀ i < n, 0 < v i) (he : ∀ i ≤ n, 0 < E i) :
    Cover τ M n (coords n τ M δ v E) δ v (fun i => extra (E i)) where
  length := hd
  extra _ _ := le_max_left _ _
  reciprocal i hi := by
    have h := he i hi
    have h' := hd i hi
    change (δ i)⁻¹ ≤ extra (E i) * exp (height τ (δ i) (E i) / τ)
    rw [stretch_exp hτ h' h]
    calc
      _ = (E i)⁻¹ * (E i / δ i) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (div_pos h h').le
        (zero_le_one.trans (le_max_left _ _))
  size i hi := by
    simp only [coords, ite_eq_left hi, vertical_exp hτ hM (hv i hi)]
    rw [mul_div_cancel₀ _ hM.ne']
  terminal := by simp [coords]

def totalProduct (e : Ends) (n j : ℕ) (δ v E : Row) :=
  (∏ i ∈ range n, v i) * ∏ i ∈ retain e n j, stretch (δ i) (E i)

theorem score_product {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    {n j : ℕ} (hn : 0 < n) {δ v E : Row} (hd : ∀ i ≤ n, 0 < δ i)
    (hv : ∀ i < n, 0 < v i) (he : ∀ i ≤ n, 0 < E i)
    {e : Ends} (hj : rightChoice e n (coords n τ M δ v E) j) :
    M^n * exp (-score e n (coords n τ M δ v E) (range n) / τ) =
      totalProduct e n j δ v E := by
  rw [score_retained hn hj, neg_sub, sub_div, sub_eq_add_neg, ← neg_div, ← sum_neg_distrib,
    sum_div, sum_div, exp_add, Real.exp_sum, Real.exp_sum]
  have hx : (∏ i ∈ retain e n j, exp ((coords n τ M δ v E i).1 / τ)) =
      ∏ i ∈ retain e n j, stretch (δ i) (E i) := by
    refine prod_congr rfl fun i hi => ?_
    have h := mem_range_succ_iff.mp (retain_subset e n j hi)
    exact stretch_exp hτ (hd i h) (he i h)
  have hy : (∏ i ∈ range n, exp (-(coords n τ M δ v E i).2 / τ)) =
      (∏ i ∈ range n, v i) / M^n := by
    rw [← card_range n] -- normalize the exponent after expanding the constant product
    have hy' : (∏ i ∈ range n, exp (-(coords n τ M δ v E i).2 / τ)) =
        ∏ i ∈ range n, v i / M := by
      refine prod_congr rfl fun i hi => ?_
      simp only [coords, ite_eq_left (mem_range.mp hi), vertical_exp hτ hM (hv i (mem_range.mp hi))]
    simpa only [card_range, prod_div_distrib, prod_const] using hy'
  rw [hx,hy,totalProduct]
  field_simp

theorem product_violation {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    {n j : ℕ} (hn : 0 < n) {δ v E : Row} (hd : ∀ i ≤ n, 0 < δ i)
    (hv : ∀ i < n, 0 < v i) (he : ∀ i ≤ n, 0 < E i)
    {e : Ends} (hj : rightChoice e n (coords n τ M δ v E) j)
    (hb : defect (score e n (coords n τ M δ v E)) (range n) ≠ 0) :
    M^n < totalProduct e n j δ v E := by
  have hneg := (score_minbad (coords_above hτ.le n M δ v E) e hn hb).1
  rw [← score_product hτ hM hn hd hv he hj]
  exact lt_mul_of_one_lt_right (pow_pos hM _)
    (one_lt_exp_iff.mpr (div_pos (neg_pos.mpr hneg) hτ))

theorem product_bridge {τ M : ℝ} (hτ : 0 < τ) (hM : 1 ≤ M)
    {n j : ℕ} (hn : 0 < n) {δ v E : Row} (hd : ∀ i ≤ n, 0 < δ i)
    (hv : ∀ i < n, 0 < v i) (he : ∀ i ≤ n, 0 < E i)
    (hj : rightChoice .bridge n (coords n τ M δ v E) j)
    (hb : defect (score .bridge n (coords n τ M δ v E)) (range n) ≠ 0)
    {J : Finset ℕ} (hJ : J ⊆ range n) :
    span n δ * traversal n δ v (bits J) ≤
      ((n : ℝ)+1) * overhead n (fun i => extra (E i)) * totalProduct .bridge n j δ v E := by
  have hm := zero_lt_one.trans_le hM
  rw [← score_product hτ hm hn hd hv he hj]
  exact (traversal_defect hτ hM (coords_cover hτ hm hd hv he)
    (coords_above hτ.le _ _ _ _ _) hn hb hJ).trans (le_of_eq (by ring))

end NonlinearEW.Positive
