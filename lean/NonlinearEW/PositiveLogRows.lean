import NonlinearEW.PositivePhysicalHeights

/-! # Tensorization of the logarithmic measurement bounds -/
open MeasureTheory Set Filter Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Zero X] [Zero Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem row_weight_le {w : X → ℝ≥0∞} {f : X → Y} {c : ℝ≥0∞}
    (hw : Measurable w) (hf : Measurable f) (hz : f 0 = 0)
    (h : ∀ g : Y → ℝ≥0∞, Measurable g →
      (∫⁻ x, w x * g (f x) ∂μ) ≤ c * ∫⁻ y, g y ∂ν)
    (n : ℕ) {F : (ℕ → Y) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, (∏ i ∈ range n, w (p i)) * F (fun i => f (p i)) ∂rowLaw μ n) ≤
      c ^ n * ∫⁻ q, F q ∂rowLaw ν n := by
  have hm (k : ℕ) : Measurable (fun p : ℕ → X => ∏ i ∈ range k, w (p i)) :=
    Finset.measurable_fun_prod _ fun i _ => hw.comp (measurable_pi_apply i)
  induction n generalizing F with
  | zero =>
    simp only [rowLaw,range_zero,pow_zero,one_mul]
    rw [lintegral_dirac' _ (by fun_prop),lintegral_dirac' _ hF]
    simp [hz]
    exact le_rfl
  | succ n ih =>
    have hpush (x : X) (p : ℕ → X) :
        (fun i => f (push x p i)) = push (f x) (fun i => f (p i)) := by
      funext i; cases i <;> rfl
    have hG : Measurable fun y => ∫⁻ q, F (push y q) ∂rowLaw ν n := by fun_prop
    rw [row_step _ (by fun_prop),row_step _ hF,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul' le_rfl (h _ hG))
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x => ?_
    simp only [prod_range_succ',push_zero,show ∀ p i, push x p (i+1) = p i from fun _ _ => rfl,
      hpush]
    simp_rw [mul_right_comm _ (w x), mul_comm _ (w x)]
    rw [lintegral_const_mul _ (by fun_prop),mul_left_comm (c^n)]
    exact mul_le_mul' le_rfl (ih (F := fun q => F (push (f x) q)) (by fun_prop))

omit [SFinite ν] in
theorem row_scalar (c : ℝ≥0∞) (n : ℕ) {F : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂rowLaw (c • μ) n) = c^n * ∫⁻ p, F p ∂rowLaw μ n := by
  induction n generalizing F with
  | zero => simp [rowLaw]
  | succ n ih =>
    conv_lhs => rw [row_step _ hF,lintegral_smul_measure,smul_eq_mul]
    conv_rhs => rw [row_step _ hF,pow_succ',mul_assoc,← lintegral_const_mul _ (by fun_prop)]
    exact congrArg (c * ·) (lintegral_congr fun x => ih (by fun_prop))

end

def verticalRow (τ M : ℝ) (v : Row) : Row := fun i => vertical τ M (v i)
def heightRow (τ : ℝ) (δ E : Row) : Row := fun i => height τ (δ i) (E i)

def reciprocal (n : ℕ) (δ : Row) := ∏ i ∈ range n, ENNReal.ofReal (δ i)⁻¹
def physical (n : ℕ) (v : Row) := ∏ i ∈ range n, ENNReal.ofReal (v i)

@[fun_prop] theorem measurable_verticalRow (τ M : ℝ) : Measurable (verticalRow τ M) := by
  unfold verticalRow vertical
  fun_prop

@[fun_prop] theorem measurable_heightRow {A : Type} [MeasurableSpace A]
    (τ : ℝ) {δ E : A → Row} (hd : Measurable δ) (he : Measurable E) :
    Measurable fun a => heightRow τ (δ a) (E a) := by
  unfold heightRow
  fun_prop

@[fun_prop] theorem measurable_reciprocal (n : ℕ) : Measurable (reciprocal n) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).inv.ennreal_ofReal

@[fun_prop] theorem measurable_physical (n : ℕ) : Measurable (physical n) :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply i).ennreal_ofReal

theorem vertical_row {α κ M : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (n : ℕ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v, physical n v * F (verticalRow (2-α) M v) ∂rowLaw (sizes α (κ*(2-α)^2) M) n) =
      ENNReal.ofReal (κ * (2-α) * M ^ (2-α)) ^ n * ∫⁻ y, F y ∂rowLaw marks n := by
  rw [← row_scalar _ _ hF]
  apply row_weight_map (w := ENNReal.ofReal) (f := vertical (2-α) M)
    (by fun_prop) (by unfold vertical; fun_prop) (by simp [vertical]) _ n hF
  intro g hg
  rw [lintegral_smul_measure,smul_eq_mul,logarithmic_size ha hk hM hg]

theorem height_row {τ T : ℝ} (hτ : 0 < τ)
    (n : ℕ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ δ, ∫⁻ E, reciprocal n δ * F (heightRow τ δ E)
      ∂rowLaw marks n ∂box n T) ≤
      ENNReal.ofReal τ⁻¹ ^ n *
        ∫⁻ x, F x ∂rowLaw (heightLaw (ENNReal.ofReal (T*τ))) n := by
  let w (z : ℝ × ℝ) := ENNReal.ofReal z.1⁻¹
  let f (z : ℝ × ℝ) := height τ z.1 z.2
  have hw : Measurable w := by unfold w; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have h (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ z, w z * g (f z) ∂(volume.restrict (Ioo 0 T)).prod marks) ≤
        ENNReal.ofReal τ⁻¹ * ∫⁻ x, g x ∂heightLaw (ENNReal.ofReal (T*τ)) := by
    rw [lintegral_prod _ (by fun_prop)]
    exact gap_height_bound hτ hg
  have he := row_weight_le hw hf (by simp [f,height]) h n hF
  rw [row_prod _ (by
    apply Measurable.mul (Finset.measurable_fun_prod _ fun i _ => hw.comp (measurable_pi_apply i))
    fun_prop)] at he
  exact he

end NonlinearEW.Positive
