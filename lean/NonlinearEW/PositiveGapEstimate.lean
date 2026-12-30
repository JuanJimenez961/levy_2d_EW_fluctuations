import NonlinearEW.PositiveSimplex

/-! # Bounds for products of retained gap factors -/
open MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem eraseRow_apply {X : Type} (j : ℕ) (p : ℕ → X) (i : ℕ) :
    eraseRow j p i = if i < j then p i else p (i+1) := by
  induction j generalizing i p with
  | zero => simp [eraseRow,rest]
  | succ j ih =>
    cases i with
    | zero => simp [eraseRow]
    | succ i => simp [eraseRow,push,ih,rest]

theorem prod_eraseRow {X Y : Type} [CommMonoid Y] (f : X → Y) {n j : ℕ} (h : j ≤ n)
    (p : ℕ → X) :
    (∏ i ∈ Finset.range n, f (eraseRow j p i)) =
      ∏ i ∈ (Finset.range (n+1)).erase j, f (p i) := by
  refine Finset.prod_bij' (fun i _ => if i < j then i else i+1)
    (fun i _ => if i < j then i else i-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_range] at *
    split <;> omega
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_range] at *
    split <;> omega
  · intro i hi
    split_ifs <;> omega
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_range] at hi
    split_ifs <;> omega
  · intro i _
    rw [eraseRow_apply]
    split <;> rfl

theorem prod_erase_last {X Y : Type} [CommMonoid Y] (f : X → Y) (n : ℕ) (p : ℕ → X) :
    (∏ i ∈ Finset.range n, f (eraseRow n p i)) =
      ∏ i ∈ Finset.range n, f (p i) := by
  exact Finset.prod_congr rfl fun i hi => by rw [eraseRow_apply, ite_eq_left (Finset.mem_range.mp hi)]

def gapCount (e : Ends) (n : ℕ) := if e = .free then n-1 else n

def freeTime (e : Ends) (T : ℝ) := if e = .free then T else 1

theorem retained_bound {e : Ends} {n j : ℕ} (hn : 0 < n) (hj : j ∈ choices e n)
    {t T : ℝ} (ht : t ≤ T) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, ∏ i ∈ retain e n j, f (lengths n t u i) ∂times n t) ≤
      ENNReal.ofReal (freeTime e T) * (∫⁻ d in Ioo 0 T, f d) ^ gapCount e n := by
  have hm (m : ℕ) : Measurable (fun p : Row => ∏ i ∈ Finset.range m, f (p i)) :=
    Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply _)
  cases e with
  | point =>
    have h := erase_clock_le (le_refl n) ht (hm n)
    simpa only [box, row_product n hf, prod_erase_last, freeTime, gapCount, retain,
      reduceCtorEq, ↓reduceIte, ENNReal.ofReal_one, one_mul] using h
  | bridge =>
    have hj' : j ≤ n := by simpa [choices] using hj
    have h := erase_clock_le hj' ht (hm n)
    simpa only [box, row_product n hf, prod_eraseRow f hj', freeTime, gapCount, retain,
      reduceCtorEq, ↓reduceIte, ENNReal.ofReal_one, one_mul] using h
  | free =>
    cases n with
    | zero => omega
    | succ n =>
      have h := free_clock_le n ht (hm n)
      simp only [freeTime,gapCount,retain,↓reduceIte,Nat.add_sub_cancel]
      simp only [box, row_product n hf, prod_erase_last] at h
      simp_rw [← prod_eraseRow f (Nat.zero_le n)]
      exact h

theorem lintegral_rpow_zero {t p : ℝ} (ht : 0 < t) (hp : -1 < p) :
    (∫⁻ s in Ioc 0 t, ENNReal.ofReal (s ^ p)) =
      ENNReal.ofReal (t ^ (p+1) / (p+1)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] (fun s => s ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Real.rpow_nonneg hs.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p+1 ≠ 0), sub_zero]

def gapFactor (α d : ℝ) : ℝ≥0∞ := 1 + ENNReal.ofReal (d ^ (-(α/2)))

@[fun_prop] theorem gapFactor_measurable (α : ℝ) : Measurable (gapFactor α) := by
  unfold gapFactor
  fun_prop

theorem gapFactor_bound {α T : ℝ} (ha : 1 < α) (hb : α < 2) (hT : 0 < T) :
    (∫⁻ d in Ioo 0 T, gapFactor α d) ≤ ENNReal.ofReal ((3*T+2)/(2-α)) := by
  have ht := sub_pos.mpr hb
  have hp : -1 < -(α/2) := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  unfold gapFactor
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
    one_mul, lintegral_rpow_zero hT hp, show -(α/2)+1 = (2-α)/2 by ring,
    ← ENNReal.ofReal_add hT.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hle : T ^ ((2-α)/2) ≤ T + 1 := by
    rcases le_total T 1 with h | h
    · exact (Real.rpow_le_one hT.le h (by positivity)).trans (le_add_of_nonneg_left hT.le)
    · have h' := Real.rpow_le_rpow_of_exponent_le h (show (2-α)/2 ≤ 1 by linarith)
      rw [Real.rpow_one] at h'
      exact h'.trans (le_add_of_nonneg_right zero_le_one)
  field_simp
  nlinarith

theorem retained_gap_bound {e : Ends} {n j : ℕ} (hn : 0 < n) (hj : j ∈ choices e n)
    {t T α : ℝ} (ht : t ≤ T) (hT : 0 < T) (ha : 1 < α) (hb : α < 2) :
    (∫⁻ u, ∏ i ∈ retain e n j, gapFactor α (lengths n t u i) ∂times n t) ≤
      ENNReal.ofReal (freeTime e T) * ENNReal.ofReal ((3*T+2)/(2-α)) ^ gapCount e n :=
  (retained_bound hn hj ht (gapFactor_measurable α)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (gapFactor_bound ha hb hT) _))

end NonlinearEW.Positive
