import NonlinearEW.PositiveSplit

/-!
# Free and fixed-endpoint coefficient integrals

The free coefficient of order `n+1` uses `n` internal gaps. With the
zero-weight fixed endpoint the coefficient of order `n` uses `n` gaps.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def minima (n : ℕ) (t : ℝ) : Measure ℝ :=
  (marks.prod (gaps n t)).map (fun z => best n (push (0,z.1) z.2))

instance (n : ℕ) (t : ℝ) : SFinite (minima n t) := by unfold minima; infer_instance

def fixed (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, hit 0 (best n (push (0,0) p)) ∂gaps n t

theorem minima_integral (n : ℕ) (t : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ v, F v ∂minima n t) =
    ∫⁻ y, ∫⁻ p, F (best n (push (0,y) p)) ∂gaps n t ∂marks := by
  have hm : Measurable (fun z : ℝ × Path => best n (push (0,z.1) z.2)) := by fun_prop
  rw [minima, lintegral_map hf hm]
  exact lintegral_prod _ (hf.comp hm).aemeasurable

theorem minima_tail (n : ℕ) (t u : ℝ) :
    minima n t (Ici u) =
      ∫⁻ y, ∫⁻ p, hit u (best n (push (0,y) p)) ∂gaps n t ∂marks := by
  rw [← lintegral_hit, minima_integral n t (measurable_hit u)]

theorem minima_zero (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    minima 0 t (Ici u) = ENNReal.ofReal (Real.exp (-u)) := by
  simp only [minima_tail, gaps_zero, lintegral_dirac, best_single, lintegral_hit, marks_tail hu]

@[simp] theorem fixed_zero (t : ℝ) : fixed 0 t = 1 := by
  simp [fixed, gaps_zero, hit]

theorem measurable_fixed (n : ℕ) : Measurable (fixed n) := by
  unfold fixed
  apply measurable_gaps n measurable_id
  unfold Function.uncurry
  exact (measurable_hit 0).comp (by fun_prop)

theorem measurable_diag (n : ℕ) : Measurable (fun b => minima n b (Ici b)) := by
  simp_rw [minima_tail]
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  apply measurable_gaps n (by fun_prop)
  unfold Function.uncurry hit
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const

theorem cross_minima (i j : ℕ) (b u : ℝ) :
    cross b u (minima i b) (minima j b) = ∫⁻ x,
      splitAt i j (fun p => hit u (best (i+j+1) (push (0,x) p))) b ∂marks := by
  have hm : Measurable (fun p : ℝ × ℝ => hit u (combine b p.1 p.2)) := by
    apply (measurable_hit u).comp
    unfold combine
    fun_prop
  have hm' (v : ℝ) : Measurable (fun w => hit u (combine b v w)) := by
    apply (measurable_hit u).comp
    unfold combine
    fun_prop
  rw [cross, minima_integral i b hm.lintegral_prod_right']
  refine lintegral_congr fun x => lintegral_congr_ae ?_
  filter_upwards [gaps_ae i b] with p hp
  rw [minima_integral j b (hm' _)]
  refine lintegral_congr fun y => lintegral_congr_ae ?_
  filter_upwards [gaps_ae j b] with q hq
  simp only [best_split hp hq x y]

private theorem split_meas (i j : ℕ) (u : ℝ) :
    Measurable (fun z : ℝ × ℝ => splitAt i j
      (fun p => hit u (best (i+j+1) (push (0,z.1) p))) z.2) := by
  apply measurable_splitAt i j measurable_snd
  unfold Function.uncurry
  exact (measurable_hit u).comp (by fun_prop)

theorem measurable_cross_minima (i j : ℕ) (u : ℝ) :
    Measurable (fun b => cross b u (minima i b) (minima j b)) := by
  simp_rw [cross_minima]
  exact (split_meas i j u).lintegral_prod_left'

theorem free_recursion (n : ℕ) (t u : ℝ) :
    minima (n+1) t (Ici u) =
      ∑ i ∈ Finset.range (n+1), ∫⁻ b in Ici t, cross b u (minima i b) (minima (n-i) b) := by
  rw [minima_tail]
  have hm (x : ℝ) : Measurable (fun p => hit u (best (n+1) (push (0,x) p))) :=
    (measurable_hit u).comp (by fun_prop)
  have hsw (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      Measurable (fun z : ℝ × ℝ => splitAt i (n-i)
        (fun p => hit u (best (n+1) (push (0,z.1) p))) z.2) := by
    have h : i + (n-i) = n := Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)
    simpa only [h] using split_meas i (n-i) u
  simp_rw [fun x => integrate_split n t (hm x)]
  rw [lintegral_finsetSum _ (fun i hi => (hsw i hi).lintegral_prod_right')]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lintegral_lintegral_swap (hsw i hi).aemeasurable]
  have he : i + (n-i) = n := Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)
  simp only [cross_minima, he]

theorem fixed_product {b : ℝ} (hb : 0 ≤ b) (i j : ℕ) :
    splitAt i j (fun p => hit 0 (best (i+j+1) (push (0,0) p))) b =
      fixed i b * minima j b (Ici b) := by
  have hm : Measurable (fun p => hit 0 (best i (push (0,0) p))) :=
    (measurable_hit 0).comp (by fun_prop)
  rw [fixed, minima_tail, ← lintegral_mul_const _ hm, splitAt]
  refine lintegral_congr_ae ?_
  filter_upwards [gaps_ae i b] with p hp
  by_cases h : 0 ≤ best i (push (0,0) p)
  · simp only [hit, ite_eq_left h, one_mul]
    refine lintegral_congr fun y => lintegral_congr_ae ?_
    filter_upwards [gaps_ae j b] with q hq
    simp only [fixed_split hb hp hq, h, true_and]
  · simp only [hit, ite_eq_right h, zero_mul]
    conv_rhs => rw [← lintegral_zero (μ := marks)]
    refine lintegral_congr fun y => ?_
    conv_rhs => rw [← lintegral_zero (μ := gaps j b)]
    refine lintegral_congr_ae ?_
    filter_upwards [gaps_ae j b] with q hq
    simp only [fixed_split hb hp hq, h, false_and, ↓reduceIte]

theorem fixed_recursion (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    fixed (n+1) t =
      ∑ i ∈ Finset.range (n+1), ∫⁻ b in Ici t, fixed i b * minima (n-i) b (Ici b) := by
  have hm : Measurable (fun p => hit 0 (best (n+1) (push (0,0) p))) :=
    (measurable_hit 0).comp (by fun_prop)
  rw [fixed, integrate_split n t hm]
  refine Finset.sum_congr rfl fun i hi => setLIntegral_congr_fun measurableSet_Ici fun b hb => ?_
  have he : i + (n-i) = n := Nat.add_sub_of_le (by have := Finset.mem_range.mp hi; omega)
  simpa only [he] using fixed_product (ht.trans hb) i (n-i)

end NonlinearEW.Positive
