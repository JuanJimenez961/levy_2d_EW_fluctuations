import NonlinearEW.Symbol

/-! Signed test kernels on the time-space used in StablePAM. -/
open MeasureTheory ProbabilityTheory Filter StablePAM Set
open scoped Topology NNReal
noncomputable section
namespace NonlinearEW

variable {d : ℕ}

/-- The assumptions required of a deterministic kernel. They allow signed tests. -/
structure Test (d : ℕ) where
  val : SpaceTime d → ℝ
  meas : Measurable val
  int : Integrable val
  sq : Integrable (fun q => (val q)^2)

def Test.opposite (B : Test d) : Test d where
  val q := - B.val q
  meas := B.meas.neg
  int := B.int.neg
  sq := by simpa only [neg_sq] using B.sq

def Test.part (B : Test d) (q : SpaceTime d) : ℝ := max (B.val q) 0

theorem Test.part_nonneg (B : Test d) (q : SpaceTime d) : 0 ≤ B.part q :=
  le_max_right _ _

theorem Test.part_meas (B : Test d) : Measurable B.part := B.meas.max measurable_const

theorem Test.part_le (B : Test d) (q : SpaceTime d) : B.part q ≤ |B.val q| :=
  max_le (le_abs_self _) (abs_nonneg _)

theorem Test.int_part (B : Test d) : Integrable B.part := by
  apply B.int.abs.mono' B.part_meas.aestronglyMeasurable
  exact ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (B.part_nonneg q)]
    exact B.part_le q

theorem part_power_bound {x p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖(max x 0) ^ p‖ ≤ |x| + x ^ 2 := by
  have hn : (0 : ℝ) ≤ max x 0 := le_max_right _ _
  have hu : max x 0 ≤ |x| := max_le (le_abs_self _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn _)]
  rcases hn.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  rcases le_total (max x 0) 1 with hl|hl
  · have hs := Real.rpow_le_rpow_of_exponent_ge h hl hp
    rw [Real.rpow_one] at hs
    linarith [sq_nonneg x]
  · have hs := Real.rpow_le_rpow_of_exponent_le hl hp2
    rw [Real.rpow_two] at hs
    nlinarith [abs_nonneg x, sq_abs x]

theorem Test.int_part_pow (B : Test d) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun q => B.part q ^ p) :=
  (B.int.abs.add B.sq).mono' (B.part_meas.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun _ => part_power_bound hp hp2)

def Test.mass (B : Test d) (α : ℝ) : ℝ := ∫ q, B.part q ^ α

def Test.variance (B : Test d) : ℝ≥0 :=
  ⟨∫ q, (B.val q)^2, integral_nonneg (fun _ => sq_nonneg _)⟩

theorem Test.mass_add_opposite (B : Test d) :
    B.mass 2 + B.opposite.mass 2 = (B.variance : ℝ) := by
  rw [Test.mass, Test.mass, ← integral_add
    (B.int_part_pow (by norm_num) le_rfl) (B.opposite.int_part_pow (by norm_num) le_rfl)]
  apply integral_congr_ae
  refine ae_of_all _ (fun q => ?_)
  simp only [Test.part, Test.opposite, Real.rpow_two]
  rcases le_total 0 (B.val q) with h|h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

theorem Test.tendsto_mass (B : Test d) {α : ℕ → ℝ}
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => B.mass (α n)) atTop (𝓝 (B.mass 2)) := by
  apply tendsto_integral_of_dominated_convergence (fun q => |B.val q| + (B.val q)^2)
  · exact fun n => (B.part_meas.pow_const (α n)).aestronglyMeasurable
  · exact B.int.abs.add B.sq
  · exact fun n => ae_of_all _ fun q => part_power_bound (ha n).le (hb n).le
  · exact ae_of_all _ fun q => tendsto_const_nhds.rpow h (Or.inr (by norm_num))

def Test.amplitude (B : Test d) (α : ℝ) (q : SpaceTime d) : ℝ :=
  noiseScale α * B.part q

theorem Test.amplitude_meas (B : Test d) (α : ℝ) :
    Measurable (B.amplitude α) := B.part_meas.const_mul _

theorem Test.amplitude_int (B : Test d) (α : ℝ) :
    Integrable (B.amplitude α) := B.int_part.const_mul _

theorem Test.amplitude_nn (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2)
    (q : SpaceTime d) : 0 ≤ B.amplitude α q :=
  mul_nonneg (noiseScale_pos ha hb).le (B.part_nonneg q)

theorem Test.amplitude_pow (B : Test d) {α p : ℝ} (ha : 1 < α) (hb : α < 2)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) : Integrable (fun q => B.amplitude α q ^ p) := by
  simp_rw [Test.amplitude, fun q => Real.mul_rpow (z := p) (noiseScale_pos ha hb).le (B.part_nonneg q)]
  exact (B.int_part_pow hp hp2).const_mul _

theorem Test.scaled_mass (B : Test d) {α : ℝ} (ha : 1 < α) (hb : α < 2) :
    (∫ q, B.amplitude α q ^ α) = ((2-α)/α) * B.mass α := by
  simp_rw [Test.amplitude, fun q => Real.mul_rpow (z := α) (noiseScale_pos ha hb).le (B.part_nonneg q),
    noiseScale_pow ha hb, integral_const_mul, Test.mass]

end NonlinearEW
