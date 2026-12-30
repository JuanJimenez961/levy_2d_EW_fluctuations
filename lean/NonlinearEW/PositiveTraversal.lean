import NonlinearEW.PositiveLengths

/-!
# The reciprocal product after arbitrary vertex deletions

Two estimates are propagated simultaneously. In the second, the total
duration cancels one denominator, so a smallest height is omitted.
-/
open Finset Real
noncomputable section
namespace NonlinearEW.Positive

private theorem lifted {τ m v x f F r d D A B : ℝ}
    (hτ : 0 < τ) (hm : 0 ≤ m) (hv : 0 < v) (hr : 1 ≤ r) (hd : 0 < d)
    (hf : f ≤ x) (hF : f ≤ F) (hi : d⁻¹ ≤ r * exp (x / τ))
    (ha : 0 ≤ A) (h : A ≤ B) (hs : D * A ≤ m * exp (-F / τ) * B) :
    v * d⁻¹ * A ≤ v * (r * exp (x / τ)) * B ∧
    (d + D) * (v * d⁻¹ * A) ≤
      (m+1) * exp (-f / τ) * (v * (r * exp (x / τ)) * B) := by
  have hr' := zero_lt_one.trans_le hr
  have hb := ha.trans h
  have hv' := mul_le_mul_of_nonneg_left hi hv.le
  have ha' : v * d⁻¹ * A ≤ v * (r * exp (x / τ)) * B := by gcongr
  have hpay : 1 ≤ exp (-f / τ) * (r * exp (x / τ)) := by
    rw [← mul_assoc, mul_comm _ r, mul_assoc, ← exp_add]
    exact one_le_mul_of_one_le_of_one_le hr (one_le_exp_iff.mpr (by
      rw [← add_div]
      exact div_nonneg (by linarith) hτ.le))
  have he : exp (-F / τ) ≤ exp (-f / τ) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hF) hτ.le)
  refine ⟨ha', ?_⟩
  rw [add_mul]
  have hd' : d * (v * d⁻¹ * A) ≤ exp (-f / τ) * (v * (r * exp (x / τ)) * B) := by
    calc
      _ = v * A := by field_simp
      _ ≤ v * B := mul_le_mul_of_nonneg_left h hv.le
      _ ≤ v * B * (exp (-f / τ) * (r * exp (x / τ))) :=
        le_mul_of_one_le_right (mul_nonneg hv.le hb) hpay
      _ = _ := by ring
  have hs' : D * (v * d⁻¹ * A) ≤ m * exp (-f / τ) * (v * (r * exp (x / τ)) * B) := by
    calc
      _ = v * d⁻¹ * (D * A) := by ring
      _ ≤ v * d⁻¹ * (m * exp (-F / τ) * B) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ v * (r * exp (x / τ)) * (m * exp (-f / τ) * B) := by gcongr
      _ = _ := by ring
  exact (add_le_add hd' hs').trans (le_of_eq (by ring))

theorem traversal_bounds {τ M : ℝ} (hτ : 0 < τ) (hM : 1 ≤ M)
    {n : ℕ} {p : Path} {δ v r : Row} (h : Cover τ M n p δ v r) (s : Bits) :
    traversal n δ v s ≤ budget τ M n p r s ∧
    span n δ * traversal n δ v s ≤
      ((n : ℝ)+1) * exp (-leastGap n p / τ) * budget τ M n p r s := by
  have hm := zero_lt_one.trans_le hM
  induction n generalizing p δ v r s with
  | zero =>
    rw [traversal, budget, bridgePin_zero, h.terminal, zero_sub, neg_neg, span_zero,
      overhead_zero, leastGap_zero, Nat.cast_zero, zero_add, pow_zero, one_mul, one_mul]
    refine ⟨h.reciprocal 0 le_rfl, ?_⟩
    rw [mul_inv_cancel₀ (h.length 0 le_rfl).ne', ← mul_assoc, mul_comm _ (r 0), mul_assoc,
      ← exp_add, neg_div, neg_add_cancel, exp_zero, mul_one]
    exact h.extra 0 le_rfl
  | succ n ih =>
    rw [traversal]
    cases hs : s 0 with
    | false =>
      rw [ite_eq_right (by decide : ¬false = true)]
      obtain ⟨hl, hu⟩ := ih h.merge (rest s)
      have hb := budget_skip hM h hs
      have he := h.merge.budget_pos hm (rest s)
      rw [span_skip, ← leastGap_remove] at hu
      refine ⟨hl.trans hb, hu.trans ?_⟩
      push_cast
      gcongr
      linarith
    | true =>
      rw [ite_eq_left rfl, span_succ, budget_take h hs, leastGap_succ, Nat.cast_succ]
      have hv : 0 < v 0 := by rw [h.size 0 (Nat.succ_pos _)]; positivity
      obtain ⟨hl, hu⟩ := ih h.drop (rest s)
      exact lifted hτ (by positivity) hv (h.extra 0 (by omega)) (h.length 0 (by omega))
        (min_le_left _ _) (min_le_right _ _) (h.reciprocal 0 (by omega))
        (h.drop.traversal_pos hm _).le hl hu

theorem traversal_bridge {τ M : ℝ} (hτ : 0 < τ) (hM : 1 ≤ M)
    {n : ℕ} {p : Path} {δ v r : Row} (h : Cover τ M n p δ v r) (J : Finset ℕ) :
    span n δ * traversal n δ v (bits J) ≤
      ((n : ℝ)+1) * M^n * overhead n r * exp (-score .bridge n p J / τ) := by
  apply (traversal_bounds hτ hM h (bits J)).2.trans
  rw [score_bridge h.terminal, budget, neg_add, add_div, exp_add]
  exact le_of_eq (by ring)

theorem traversal_defect {τ M : ℝ} (hτ : 0 < τ) (hM : 1 ≤ M)
    {n : ℕ} {p : Path} {δ v r : Row} (h : Cover τ M n p δ v r)
    (hp : above (n+1) 0 p) (hn : 0 < n)
    (hd : defect (score .bridge n p) (range n) ≠ 0)
    {J : Finset ℕ} (hJ : J ⊆ range n) :
    span n δ * traversal n δ v (bits J) ≤
      ((n : ℝ)+1) * M^n * overhead n r * exp (-score .bridge n p (range n) / τ) := by
  have hle := (score_minbad hp .bridge hn hd).2 J hJ
  have hr := h.overhead_pos
  have hm := zero_lt_one.trans_le hM
  exact (traversal_bridge hτ hM h J).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hle) hτ.le)) (by positivity))

end NonlinearEW.Positive
