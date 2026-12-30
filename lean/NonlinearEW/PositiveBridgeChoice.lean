import NonlinearEW.PositiveRace
import NonlinearEW.PositiveTwoBlocks

/-!
# Two fixed endpoints and exponential gap selection

Choosing a minimal clock removes one reciprocal length factor in the
squared heat density. The two residual pieces can then be bounded using
the one-endpoint series.
-/
open MeasureTheory Function Finset Real Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem height_lower {τ d a b : ℝ} (hτ : 0 ≤ τ) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : a ≤ b) : height τ d a ≤ height τ d b := by
  apply mul_le_mul_of_nonneg_left _ hτ
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  exact max_le_max le_rfl (log_le_log (div_pos h hd) (div_le_div_of_nonneg_right hb hd.le))

theorem bridge_choice {n j : ℕ} (hj : j ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    {δ E : Row} (hd : ∀ i ≤ n, 0 < δ i) (hE : ∀ i ≤ n, 0 < E i)
    (hw : wins n j δ E) (M : ℝ) (v : Row) :
    ENNReal.ofReal (flag (score .bridge n (coords n τ M δ v E)) (range n)) ≤
      twoBlocks n j (heightRow τ (eraseRow j δ) (remainderRow n j δ E)) (verticalRow τ M v) := by
  by_cases h : valid (score .bridge n (coords n τ M δ v E)) (range n)
  · have hmin : ∀ i ≤ n, (coords n τ M δ v E j).1 ≤ (coords n τ M δ v E i).1 := by
      intro i hi
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl
        (log_le_log (div_pos (hE j hj) (hd j hj)) ((wins_iff hj hd).mp hw i hi))) hτ
    rw [flag_one h,ENNReal.ofReal_one]
    apply le_of_eq
    symm
    apply twoBlocks_valid hj hmin h
    intro i hi
    have hd' : 0 < eraseRow j δ i := by
      rw [eraseRow_apply]
      split <;> exact hd _ (by omega)
    have hq : 0 ≤ remainderRow n j δ E i := by
      rw [remainderRow,residual,ite_eq_left hi]
      exact sub_nonneg.mpr (hw i hi)
    have hl : remainderRow n j δ E i ≤ eraseRow j E i := by
      rw [remainderRow,residual,ite_eq_left hi]
      exact sub_le_self _ (mul_nonneg (div_pos (hE j hj) (hd j hj)).le hd'.le)
    refine ⟨mul_nonneg hτ (le_max_left _ _),?_,?_⟩
    · refine le_trans (height_lower hτ hd' hq hl) (le_of_eq ?_)
      rw [eraseRow_apply,eraseRow_apply,eraseRow_apply]
      split <;> rfl
    · simp [coords,verticalRow,hi]
  · rw [flag_zero h,ENNReal.ofReal_zero]
    exact bot_le

theorem bridge_chi {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (M : ℝ)
    {n : ℕ} {u : Row} (hu : descending n t u) (v : Row) :
    ENNReal.ofReal (chi .bridge n τ M t u v) ≤
      ∑ j ∈ range (n+1), ENNReal.ofReal (lengths n t u j / t) *
        ∫⁻ E, twoBlocks n j (heightRow τ (eraseRow j (lengths n t u)) E)
          (verticalRow τ M v) ∂rowLaw marks n := by
  have hd := lengths_pos ht hu
  have h := race_bound hd
    (D := fun E => ENNReal.ofReal (checkPath .bridge n τ M t u v E))
    (G := fun j E => twoBlocks n j (heightRow τ (eraseRow j (lengths n t u)) E)
      (verticalRow τ M v))
    (by intro j; fun_prop) (fun j hj _ hE hw => bridge_choice hj hτ hd hE hw M v)
  rw [span_lengths] at h
  rw [ofReal_chi]
  exact h

theorem reciprocal_erase {n j : ℕ} (hj : j ≤ n) (δ : Row) :
    reciprocal (n+1) δ = ENNReal.ofReal (δ j)⁻¹ * reciprocal n (eraseRow j δ) := by
  unfold reciprocal
  rw [prod_eraseRow (fun d : ℝ => ENNReal.ofReal d⁻¹) hj]
  exact (mul_prod_erase _ _ (mem_range.mpr (Nat.lt_succ_of_le hj))).symm

theorem shape_cancel {n j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : 0 < t)
    {u : Row} (hu : descending n t u) :
    shape .bridge n t u * ENNReal.ofReal (lengths n t u j / t) =
      heatUnit ^ n * reciprocal n (eraseRow j (lengths n t u)) := by
  have hd := lengths_pos ht hu j hj
  have he : ENNReal.ofReal t * ENNReal.ofReal (lengths n t u j)⁻¹ *
      ENNReal.ofReal (lengths n t u j / t) = 1 := by
    rw [← ENNReal.ofReal_mul ht.le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one]
    congr 1
    field_simp
  rw [shape,reciprocal_erase hj]
  conv_rhs => rw [← one_mul (heatUnit ^ n),← he]
  ring

end NonlinearEW.Positive
