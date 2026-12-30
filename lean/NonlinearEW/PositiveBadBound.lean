import NonlinearEW.PositiveBad

/-!
# Geometric estimate for signed differences (Lemma bad)

The estimate holds on the full range `1+q < α < 2`. Keeping one fewer
time gap in the spatially free case gives the extra factor `T(2-α)`.
-/
open MeasureTheory Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def badConstant (q T : ℝ) := 8 * auxConstant q ^ 2 * (3*T+2)

def badFactor (e : Ends) (τ T : ℝ) := if e = .free then T*τ else 1

def badBound (e : Ends) (n : ℕ) (α κ M T q : ℝ) :=
  badFactor e (2-α) T * ((2-α)/(α-1-q)) * (badConstant q T * κ * M ^ (1+q-α)) ^ n

theorem badConstant_pos {q T : ℝ} (hq : q < 1) (hT : 0 < T) : 0 < badConstant q T := by
  have hx := zero_lt_one.trans_le (auxConstant_ge hq)
  unfold badConstant
  positivity

theorem badFactor_pos (e : Ends) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) : 0 < badFactor e τ T := by
  unfold badFactor
  split <;> positivity

theorem badBound_nonneg {α κ M T q : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hk : 0 ≤ κ) (hM : 0 < M) (hT : 0 < T) (e : Ends) (n : ℕ) :
    0 ≤ badBound e n α κ M T q := by
  have hx := badConstant_pos (q := q) (by linarith) hT
  have hτ := sub_pos.mpr hb
  have hf := badFactor_pos e hτ hT
  have he : 0 < α-1-q := by linarith
  unfold badBound
  positivity

private theorem powers_cancel {τ : ℝ} (hτ : 0 < τ) (e : Ends) (T : ℝ)
    {n : ℕ} (hn : 0 < n) (X : ℝ) :
    (τ^2)^n * (2/τ) ^ (n-1) * (freeTime e T * (X/τ) ^ gapCount e n) =
      badFactor e τ T * τ * 2 ^ (n-1) * X ^ gapCount e n := by
  cases n with
  | zero => omega
  | succ n =>
    cases e <;> simp only [div_pow,gapCount,badFactor,freeTime,reduceCtorEq,↓reduceIte,
      Nat.add_sub_cancel,pow_succ] <;> field_simp <;> ring

theorem rawBound_eq {α κ M T q : ℝ} (hb : α < 2) (e : Ends)
    {n : ℕ} (hn : 0 < n) :
    rawBound e n α (κ*(2-α)^2) M T q =
      badFactor e (2-α) T * ((2-α)/(α-1-q)) * (κ * M ^ (1+q-α)) ^ n *
      ((((n:ℝ)+1) ^ q) * ((n:ℝ)+1) * auxConstant q ^ (n+1) *
        2 ^ (n-1) * (3*T+2) ^ gapCount e n) := by
  have h := powers_cancel (sub_pos.mpr hb) e T hn (3*T+2)
  rw [rawBound,badScale,sizeScale,
    show κ*(2-α)^2*M ^ (1+q-α) = (κ*M ^ (1+q-α))*(2-α)^2 by ring,mul_pow]
  calc
    _ = ((n:ℝ)+1) ^ q * ((n:ℝ)+1) * auxConstant q ^ (n+1) *
        (κ * M ^ (1+q-α)) ^ n / (α-1-q) *
        (((2-α)^2)^n * (2/(2-α)) ^ (n-1) * (freeTime e T * ((3*T+2)/(2-α)) ^ gapCount e n))
        := by ring
    _ = _ := by rw [h]; ring

theorem badCoefficient_bound {q T : ℝ} (hq : q < 1) (hT : 0 < T)
    (e : Ends) {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)+1) ^ q * ((n:ℝ)+1) * auxConstant q ^ (n+1) * 2 ^ (n-1) *
      (3*T+2) ^ gapCount e n ≤ badConstant q T ^ n := by
  have hcard : (n:ℝ)+1 ≤ 2 ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have hpow := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ)+1 by simp) hq.le
  rw [Real.rpow_one] at hpow
  have hx := auxConstant_ge hq
  have hg : gapCount e n ≤ n := by unfold gapCount; split <;> omega
  have ha : auxConstant q ^ (n+1) ≤ (auxConstant q ^ 2) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have hf : 1 ≤ 3*T+2 := by linarith
  calc
    _ ≤ (2:ℝ)^n * 2^n * (auxConstant q ^ 2) ^ n * 2^n * (3*T+2)^n := by
      have hx' := zero_lt_one.trans_le hx
      have h := hpow.trans hcard
      gcongr <;> norm_num
    _ = _ := by
      rw [badConstant,mul_pow,mul_pow,show (8:ℝ)=2*2*2 by norm_num,mul_pow,mul_pow]
      ring

theorem rawBound_le {α κ M T q : ℝ} (ha : 1+q < α) (hb : α < 2)
    (hk : 0 ≤ κ) (hM : 0 < M) (hT : 0 < T) (e : Ends)
    {n : ℕ} (hn : 0 < n) :
    rawBound e n α (κ*(2-α)^2) M T q ≤ badBound e n α κ M T q := by
  have hτ := sub_pos.mpr hb
  have hf := badFactor_pos e hτ hT
  have he : 0 < α-1-q := by linarith
  rw [rawBound_eq hb e hn]
  refine (mul_le_mul_of_nonneg_left (badCoefficient_bound (by linarith : q < 1) hT e hn)
    (by positivity)).trans (le_of_eq ?_)
  rw [badBound]
  simp only [mul_pow]
  ring

/-- The time, size and auxiliary integral in the estimate (bad).
The factor `κ` is the intensity parameter `K / (2-α)^2`. -/
theorem bad_bound {α κ M t T q : ℝ} (ha : 1+q < α) (hb : α < 2) (hq : 0 ≤ q)
    (hk : 0 ≤ κ) (hM : 1 ≤ M) (ht : 0 < t) (hT : t ≤ T)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n) (e : Ends) :
    badIntegral e n α (κ*(2-α)^2) M t q J ≤ ENNReal.ofReal (badBound e n α κ M T q) :=
  (bad_bound_raw ha hb hq (by positivity) hM ht hT hn hJ e).trans
    (ENNReal.ofReal_le_ofReal (rawBound_le ha hb hk (zero_lt_one.trans_le hM)
      (ht.trans_le hT) e hn))

end NonlinearEW.Positive
