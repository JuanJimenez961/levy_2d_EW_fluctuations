import NonlinearEW.PositiveObservables

/-!
# Size and length integrals for a single chain

The number of sizes is `m`, the number of retained lengths is `n`.
The lengths are integrated over the box after dropping their span
constraint.
-/
open MeasureTheory Set Real Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def blockMass (m n : ℕ) (α κ M : ℝ) (I : Row → Row → ℝ≥0∞) (δ : Row) :=
  ∫⁻ v, reciprocal n δ * physical m v *
    (∫⁻ E, I (heightRow (2-α) δ E) (verticalRow (2-α) M v) ∂rowLaw marks n)
      ∂rowLaw (sizes α (κ*(2-α)^2) M) m

theorem measurable_blockMass (m n : ℕ) (α κ M : ℝ) {I : Row → Row → ℝ≥0∞}
    (hI : Measurable (uncurry I)) : Measurable (blockMass m n α κ M I) := by
  unfold blockMass
  apply Measurable.lintegral_prod_right
  unfold uncurry
  apply Measurable.mul (by fun_prop)
  apply Measurable.lintegral_prod_right
  unfold uncurry
  exact hI.comp (show Measurable fun a : (Row × Row) × Row =>
    (heightRow (2-α) a.1.1 a.2,verticalRow (2-α) M a.1.2) by fun_prop)

private theorem gap_integral (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (T : ℝ)
    {I : Row → Row → ℝ≥0∞} (hI : Measurable (uncurry I)) (y : Row) :
    (∫⁻ δ, reciprocal n δ * (∫⁻ E, I (heightRow τ δ E) y ∂rowLaw marks n) ∂box n T) ≤
      ENNReal.ofReal τ⁻¹ ^ n * ∫⁻ x, I x y
        ∂rowLaw (heightLaw (ENNReal.ofReal (T * τ))) n := by
  have h : Measurable (fun x => I x y) := hI.comp (measurable_id.prodMk measurable_const)
  refine le_trans (le_of_eq ?_) (height_row hτ n h)
  refine lintegral_congr fun δ => ?_
  rw [lintegral_const_mul _ (by exact h.comp (measurable_heightRow τ measurable_const measurable_id))]

theorem measurable_section {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {G : X → Y → Z} (hG : Measurable (uncurry G)) (x : X) :
    Measurable (G x) := hG.comp (measurable_const.prodMk measurable_id)

theorem blockMass_bound {α κ M : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (T : ℝ) (m n : ℕ) {I : Row → Row → ℝ≥0∞} (hI : Measurable (uncurry I)) :
    (∫⁻ δ, blockMass m n α κ M I δ ∂box n T) ≤
      ENNReal.ofReal (κ * (2-α) * M ^ (2-α)) ^ m *
        (ENNReal.ofReal (2-α)⁻¹ ^ n *
          ∫⁻ y, ∫⁻ x, I x y ∂rowLaw (heightLaw (ENNReal.ofReal (T*(2-α)))) n ∂rowLaw marks m) := by
  let G (δ y : Row) := reciprocal n δ *
    (∫⁻ E, I (heightRow (2-α) δ E) y ∂rowLaw marks n)
  have hG : Measurable (uncurry G) := by
    unfold uncurry G
    apply Measurable.mul (by fun_prop)
    apply Measurable.lintegral_prod_right
    unfold uncurry
    exact hI.comp (show Measurable fun a : (Row × Row) × Row =>
      (heightRow (2-α) a.1.1 a.2,a.1.2) by fun_prop)
  have hs (δ : Row) : blockMass m n α κ M I δ =
      ENNReal.ofReal (κ * (2-α) * M ^ (2-α)) ^ m *
        ∫⁻ y, G δ y ∂rowLaw marks m := by
    have hf : Measurable (G δ) := measurable_section hG δ
    rw [← vertical_row ha hk hM m hf,blockMass]
    exact lintegral_congr fun v => by unfold G; ring
  simp_rw [hs]
  rw [lintegral_const_mul _ hG.lintegral_prod_right,lintegral_lintegral_swap hG.aemeasurable,
    ← lintegral_const_mul _ hI.lintegral_prod_left]
  exact mul_le_mul' le_rfl (lintegral_mono fun y => gap_integral n (sub_pos.mpr ha) T hI y)

/-- The variable of the two series after size truncation. -/
def zParam (κ M τ : ℝ) := κ * M ^ τ / (4 * π)

def heatUnit : ℝ≥0∞ := ENNReal.ofReal (4*π)⁻¹

theorem physical_constant {τ κ M : ℝ} (hτ : 0 < τ) (hk : 0 ≤ κ) (hM : 0 < M) :
    heatUnit * ENNReal.ofReal (κ * τ * M ^ τ) * ENNReal.ofReal τ⁻¹ =
      ENNReal.ofReal (zParam κ M τ) := by
  unfold heatUnit zParam
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem free_constant {τ κ M : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (κ * τ * M ^ τ) =
      ENNReal.ofReal (4*π*τ) * ENNReal.ofReal (zParam κ M τ) := by
  unfold zParam
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem reciprocal_erase_last (n : ℕ) (δ : Row) :
    reciprocal n (eraseRow n δ) = reciprocal n δ :=
  prod_erase_last (fun d => ENNReal.ofReal (d:ℝ)⁻¹) n δ

/-- Spatial mass factor from squaring the heat kernels, without
the two test functions or the initial data in the free case. -/
def shape (e : Ends) (n : ℕ) (t : ℝ) (u : Row) : ℝ≥0∞ :=
  match e with
  | .free => heatUnit ^ (n-1) * reciprocal (n-1) (rest (lengths n t u))
  | .point => heatUnit ^ n * reciprocal n (lengths n t u)
  | .bridge => heatUnit ^ n * (ENNReal.ofReal t * reciprocal (n+1) (lengths n t u))

@[fun_prop] theorem measurable_shape {A : Type} [MeasurableSpace A]
    (e : Ends) (n : ℕ) {t : A → ℝ} {u : A → Row} (ht : Measurable t) (hu : Measurable u) :
    Measurable fun a => shape e n (t a) (u a) := by
  cases e <;> simp only [shape] <;> fun_prop

def energy (e : Ends) (n : ℕ) (α κ M t : ℝ) :=
  ∫⁻ u, ∫⁻ v, shape e n t u * physical n v * ENNReal.ofReal (chi e n (2-α) M t u v)
    ∂rowLaw (sizes α (κ*(2-α)^2) M) n ∂times n t

end NonlinearEW.Positive
