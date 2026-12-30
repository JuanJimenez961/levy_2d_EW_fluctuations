import NonlinearEW.PositivePointEnergy
import NonlinearEW.OrderedSpatial

/-!
# Testing the last heat kernel in space

The last heat kernel is integrated against the absolute value of
the signed test. Its mass may be estimated in either variable.
-/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

def testHeat (h : Plane → ℝ) (t : ℝ) (y : Plane) := ∫⁻ x, ‖h x‖ₑ * heat t x y

theorem testHeat_measurable {h : Plane → ℝ} (hh : Measurable h)
    {A : Type} [MeasurableSpace A] {t : A → ℝ} {y : A → Plane}
    (ht : Measurable t) (hy : Measurable y) : Measurable fun a => testHeat h (t a) (y a) := by
  unfold testHeat
  fun_prop

theorem testHeat_bound {h : Plane → ℝ} {H : ℝ≥0∞} (hh : ∀ x, ‖h x‖ₑ ≤ H)
    {t : ℝ} (ht : 0 < t) (y : Plane) : testHeat h t y ≤ H := by
  unfold testHeat
  refine (lintegral_mono fun x => mul_le_mul' (hh x) le_rfl).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (by fun_prop),heat_mass_left ht,mul_one]

theorem testHeat_mass {h : Plane → ℝ} (hh : Measurable h) {t : ℝ} (ht : 0 < t) :
    (∫⁻ y, testHeat h t y) = ∫⁻ x, ‖h x‖ₑ := by
  unfold testHeat
  rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop)]
  exact lintegral_congr fun x => by
    rw [lintegral_const_mul _ (by fun_prop),heat_lintegral_eq_one ht,mul_one]

theorem testHeat_square {h : Plane → ℝ} (hh : Measurable h)
    {H : ℝ≥0∞} (hH : ∀ x, ‖h x‖ₑ ≤ H) {t : ℝ} (ht : 0 < t) :
    (∫⁻ y, testHeat h t y ^ 2) ≤ H * ∫⁻ x, ‖h x‖ₑ := by
  have hm : Measurable (testHeat h t) := testHeat_measurable hh measurable_const measurable_id
  rw [← testHeat_mass hh ht,← lintegral_const_mul _ hm]
  exact lintegral_mono fun y => by rw [sq]; exact mul_le_mul' (testHeat_bound hH ht y) le_rfl

def spatialRow (g : ℝ × Plane → ℝ≥0∞) (n : ℕ) (t : ℝ) (h : Plane → ℝ)
    (u : Row) (w : ℕ → Plane) :=
  testHeat h (t-u 0) (w 0) * traceRow heat g n (u 0,w 0) (rest u) (rest w)

variable {g : ℝ × Plane → ℝ≥0∞} {h : Plane → ℝ} {n : ℕ} {t : ℝ} {u : Row}

theorem spatialRow_measurable (hg : Measurable g) (n : ℕ) (t : ℝ) (hh : Measurable h) :
    Measurable (uncurry (spatialRow g n t h)) := by
  unfold uncurry spatialRow
  exact (testHeat_measurable hh (by fun_prop) (by fun_prop)).mul
    (measurable_traceRow measurable_heat hg n (by fun_prop) (by fun_prop) (by fun_prop))

theorem spatialRow_bound (hh : Measurable h) (β b L : ℝ) (g : ℝ × Plane → ℝ≥0∞)
    (n : ℕ) (t : ℝ) (p : Ordered.Path Plane) :
    ‖Ordered.spatialKernel (weight β b L) 0 g (n+1) t h p‖ₑ ≤
      band β b L (n+1) t p * spatialRow g n t h (clockRow p) (placeRow p) := by
  refine (Ordered.spatialKernel_le _ _ _ _ _ _ _).trans (le_of_eq ?_)
  unfold spatialRow testHeat
  rw [← lintegral_mul_const _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [heatProduct_rows,traceRow]
  ring

theorem spatial_square_eq (hg : Measurable g) (hh : Measurable h)
    (n : ℕ) (t : ℝ) (u : Row) :
    (∫⁻ w, spatialRow g n t h u w ^ 2 ∂rowLaw volume (n+1)) =
      ∫⁻ y, testHeat h (t-u 0) y ^ 2 *
        ∫⁻ w, traceRow heat g n (u 0,y) (rest u) w ^ 2 ∂rowLaw volume n := by
  have hm := measurable_section (spatialRow_measurable hg n t hh) u
  rw [row_step _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only [spatialRow,push_zero,rest_push,mul_pow]
  exact lintegral_const_mul _ (by exact (traceRow_measurable hg _ _ _).pow_const 2)

theorem spatial_square_test (hg : Measurable g) (hh : Measurable h)
    {G H : ℝ≥0∞} (hG : ∀ q, 0 < q.1 → g q ≤ G) (hH : ∀ x, ‖h x‖ₑ ≤ H)
    (hu : descending (n+1) t u) :
    (∫⁻ w, spatialRow g n t h u w ^ 2 ∂rowLaw volume (n+1)) ≤
      (H * (∫⁻ x, ‖h x‖ₑ) * G^2) * shape .free (n+1) t u := by
  rw [spatial_square_eq hg hh, shape_free_step]
  have hm : Measurable (testHeat h (t-u 0)) :=
    testHeat_measurable hh measurable_const measurable_id
  refine (lintegral_mono fun y => mul_le_mul' le_rfl
    (point_square hG (q := (u 0,y)) hu.1.1 hu.2)).trans ?_
  dsimp only
  rw [lintegral_mul_const _ (by exact hm.pow_const 2),mul_assoc (_ * _) (G^2)]
  exact mul_le_mul' (testHeat_square hh hH (sub_pos.mpr hu.1.2)) le_rfl

end NonlinearEW.Positive
