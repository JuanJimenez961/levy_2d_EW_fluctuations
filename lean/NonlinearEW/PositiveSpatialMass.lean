import NonlinearEW.PositiveSpatialTrace

/-! # Spatial estimates with an integrable initial profile -/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

variable {g : ℝ × Plane → ℝ≥0∞} {h : Plane → ℝ} {n : ℕ} {t : ℝ} {u : Row}

theorem traceRow_reverse_mass (hg : Measurable g) {A : ℝ≥0∞}
    (hA : ∀ s, 0 < s → (∫⁻ y, g (s,y)) ≤ A)
    (ht : 0 < t) (hu : descending n t u) :
    (∫⁻ y, ∫⁻ w, traceRow halfHeat g n (t,y) u w ∂rowLaw volume n) ≤ A := by
  induction n generalizing t u with
  | zero =>
    simp only [rowLaw,lintegral_dirac,traceRow]
    exact hA _ ht
  | succ n ih =>
    let F (z : Plane) := ∫⁻ w, traceRow halfHeat g n (u 0,z) (rest u) w ∂rowLaw volume n
    have hm : Measurable F := by
      unfold F
      apply Measurable.lintegral_prod_right
      unfold uncurry
      exact measurable_traceRow halfHeat_transition.measurable hg n (by fun_prop)
        measurable_const measurable_snd
    have he (y : Plane) :
        (∫⁻ w, traceRow halfHeat g (n+1) (t,y) u w ∂rowLaw volume (n+1)) =
          ∫⁻ z, F z * halfHeat (t-u 0) y z := by
      have hm' (k : ℕ) (q : ℝ × Plane) (v : Row) : Measurable (traceRow halfHeat g k q v) :=
        measurable_traceRow halfHeat_transition.measurable hg k measurable_const measurable_const
          measurable_id
      rw [row_step _ (hm' _ _ _)]
      refine lintegral_congr fun z => ?_
      simp only [traceRow,rest_push,push_zero]
      exact lintegral_mul_const _ (hm' _ _ _)
    simp_rw [he]
    rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop)]
    refine le_trans (le_of_eq ?_) (ih hu.1.1 hu.2)
    refine lintegral_congr fun z => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    unfold halfHeat
    rw [heat_mass_left (half_pos (sub_pos.mpr hu.1.2)),mul_one]
    rfl

theorem traceRow_reverse_square (hg : Measurable g) {G A : ℝ≥0∞}
    (hG : ∀ q, 0 < q.1 → g q ≤ G) (hA : ∀ s, 0 < s → (∫⁻ y, g (s,y)) ≤ A)
    (ht : 0 < t) (hu : descending n t u) :
    (∫⁻ y, ∫⁻ w, traceRow heat g n (t,y) u w ^ 2 ∂rowLaw volume n) ≤
      shape .point n t u * (G * A) := by
  let g₂ := fun q => g q ^ 2
  have hm : Measurable g₂ := hg.pow_const 2
  have hA' (s : ℝ) (hs : 0 < s) : (∫⁻ y, g₂ (s,y)) ≤ G * A := by
    refine le_trans ?_ (mul_le_mul' le_rfl (hA s hs))
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_mono fun y => by
      rw [show g₂ (s,y) = g (s,y) * g (s,y) from sq _]
      exact mul_le_mul' (hG _ hs) le_rfl
  have hj : Measurable fun y => ∫⁻ w, traceRow halfHeat g₂ n (t,y) u w ∂rowLaw volume n :=
    (show Measurable fun z : Plane × (ℕ → Plane) => traceRow halfHeat g₂ n (t,z.1) u z.2 from
      measurable_traceRow halfHeat_transition.measurable hm _ (by fun_prop)
        measurable_const measurable_snd).lintegral_prod_right'
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (traceRow_reverse_mass hm hA' ht hu))
  rw [← lintegral_const_mul _ hj]
  refine lintegral_congr fun y => ?_
  simp_rw [traceRow_square g (q := (t,y)) hu]
  exact lintegral_const_mul _ (measurable_traceRow halfHeat_transition.measurable hm _
    measurable_const measurable_const measurable_id)

theorem spatial_square_initial (hg : Measurable g) (hh : Measurable h)
    {G H A : ℝ≥0∞} (hG : ∀ q, 0 < q.1 → g q ≤ G) (hH : ∀ x, ‖h x‖ₑ ≤ H)
    (hA : ∀ s, 0 < s → (∫⁻ y, g (s,y)) ≤ A) (hu : descending (n+1) t u) :
    (∫⁻ w, spatialRow g n t h u w ^ 2 ∂rowLaw volume (n+1)) ≤
      (H ^ 2 * (G * A)) * shape .free (n+1) t u := by
  have hm : Measurable fun y =>
      ∫⁻ w, traceRow heat g n (u 0,y) (rest u) w ^ 2 ∂rowLaw volume n := by
    apply Measurable.lintegral_prod_right
    unfold uncurry
    exact (measurable_traceRow measurable_heat hg n
      (show Measurable fun z : Plane × (ℕ → Plane) => (u 0,z.1) by fun_prop)
      (measurable_const (a := rest u)) measurable_snd).pow_const 2
  rw [spatial_square_eq hg hh,shape_free_step]
  refine (lintegral_mono fun y => mul_le_mul'
    (pow_le_pow_left' (testHeat_bound hH (sub_pos.mpr hu.1.2) y) 2) le_rfl).trans ?_
  rw [lintegral_const_mul _ hm]
  exact (mul_le_mul' le_rfl (traceRow_reverse_square hg hG hA hu.1.1 hu.2)).trans
    (le_of_eq (by ring))

end NonlinearEW.Positive
