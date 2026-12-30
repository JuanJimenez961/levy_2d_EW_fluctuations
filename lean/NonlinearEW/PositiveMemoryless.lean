import NonlinearEW.PositiveRowOrder

/-!
# Conditioning exponential marks to exceed given thresholds

The residual marks have their original joint distribution. We also
compute the Laplace integral used to identify the winning probability.
-/
open MeasureTheory Function Finset Real Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem marks_memory {a : ℝ} (ha : 0 ≤ a) :
    (marks.restrict (Ici a)).map (fun x => x-a) = ENNReal.ofReal (exp (-a)) • marks := by
  apply Measure.ext_of_Ici
  intro b
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.restrict_apply (measurableSet_Ici.preimage (by fun_prop)),smul_apply,smul_eq_mul]
  have he : (fun x : ℝ => x - a) ⁻¹' (Ici b) = Ici (b+a) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ici,le_sub_iff_add_le]
  rw [he]
  rcases le_total 0 b with h | h
  · rw [inter_eq_self_of_subset_left (Set.Ici_subset_Ici.mpr (by linarith)),
      marks_tail (add_nonneg h ha),marks_tail h,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,neg_add,add_comm]
  · rw [inter_eq_self_of_subset_right (Set.Ici_subset_Ici.mpr (by linarith)),
      marks_tail ha,marks_nonpos h,mul_one]

theorem marks_residual {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in Ici a, F (x-a) ∂marks) = ENNReal.ofReal (exp (-a)) * ∫⁻ x, F x ∂marks := by
  rw [← lintegral_map hF (by fun_prop),marks_memory ha,lintegral_smul_measure,smul_eq_mul]

theorem marks_laplace {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ z, ENNReal.ofReal (exp (-(z/a)*(b-a))) ∂marks) = ENNReal.ofReal (a/b) := by
  have h : -(b/a) < 0 := neg_lt_zero.mpr (div_pos hb ha)
  rw [marks,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have he (z : ℝ) : ENNReal.ofReal (exp (-z)) * ENNReal.ofReal (exp (-(z/a)*(b-a))) =
      ENNReal.ofReal (exp (-(b/a)*z)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    field_simp
    ring
  simp only [Pi.mul_apply,he]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h 0)
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le),integral_exp_mul_Ioi h 0]
  simp [div_div_eq_mul_div]

def residual (n : ℕ) (δ : Row) (r : ℝ) (p : Row) : Row :=
  fun i => if i < n then p i - r * δ i else 0

def exceeds (n : ℕ) (δ : Row) (r : ℝ) (p : Row) : Prop := ∀ i < n, r * δ i ≤ p i

theorem residual_push (n : ℕ) (δ : Row) (r x : ℝ) (p : Row) :
    residual (n+1) δ r (push x p) = push (x-r*δ 0) (residual n (rest δ) r p) := by
  funext i
  cases i <;> simp [residual,push,rest]

theorem exceeds_push (n : ℕ) (δ : Row) (r x : ℝ) (p : Row) :
    exceeds (n+1) δ r (push x p) ↔ r * δ 0 ≤ x ∧ exceeds n (rest δ) r p := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos _),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨hx,hp⟩ i hi
    cases i with
    | zero => exact hx
    | succ i => exact hp i (Nat.lt_of_succ_lt_succ hi)

@[fun_prop] theorem measurable_residual {A : Type} [MeasurableSpace A]
    (n : ℕ) (δ : Row) {r : A → ℝ} {p : A → Row} (hr : Measurable r) (hp : Measurable p) :
    Measurable fun a => residual n δ (r a) (p a) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < n <;> simp only [residual,hi,↓reduceIte] <;> fun_prop

theorem measurable_exceeds {A : Type} [MeasurableSpace A]
    (n : ℕ) (δ : Row) {r : A → ℝ} {p : A → Row} (hr : Measurable r) (hp : Measurable p) :
    MeasurableSet {a | exceeds n δ (r a) (p a)} := by
  simp only [exceeds,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (hr.mul measurable_const) ((measurable_pi_apply i).comp hp)

theorem row_residual {n : ℕ} {δ : Row} (hd : ∀ i < n, 0 < δ i) {r : ℝ} (hr : 0 ≤ r)
    {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in {p | exceeds n δ r p}, F (residual n δ r p) ∂rowLaw marks n) =
      ENNReal.ofReal (exp (-r*(∑ i ∈ range n, δ i))) * ∫⁻ p, F p ∂rowLaw marks n := by
  induction n generalizing δ F with
  | zero =>
    simp [exceeds,rowLaw]
    rfl
  | succ n ih =>
    have hm : MeasurableSet {p | exceeds (n+1) δ r p} :=
      measurable_exceeds _ _ measurable_const measurable_id
    have h (x : ℝ) :
        (∫⁻ p, {p | exceeds (n+1) δ r p}.indicator
          (fun p => F (residual (n+1) δ r p)) (push x p) ∂rowLaw marks n) =
        (Ici (r * δ 0)).indicator (fun x =>
          ENNReal.ofReal (exp (-r*(∑ i ∈ range n, rest δ i))) *
            ∫⁻ p, F (push (x-r*δ 0) p) ∂rowLaw marks n) x := by
      by_cases hx : r * δ 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Ici (r*δ 0) from hx),
          ← ih (δ := rest δ) (fun i hi => hd (i+1) (Nat.succ_lt_succ hi))
            (F := fun p => F (push (x-r*δ 0) p)) (by fun_prop),
          ← lintegral_indicator (show MeasurableSet {p | exceeds n (rest δ) r p} from
            measurable_exceeds _ _ measurable_const measurable_id)]
        refine lintegral_congr fun p => ?_
        by_cases hp : exceeds n (rest δ) r p <;> simp [Set.indicator,exceeds_push,hx,hp,residual_push]
      · simp [Set.indicator,exceeds_push,hx]
    have hG : Measurable (fun x => ∫⁻ p, F (push x p) ∂rowLaw marks n) := by fun_prop
    rw [← lintegral_indicator hm,row_step _ (by apply Measurable.indicator _ hm; fun_prop)]
    simp_rw [h]
    rw [lintegral_indicator measurableSet_Ici,lintegral_const_mul _ (by fun_prop),
      marks_residual (mul_nonneg hr (hd 0 (Nat.succ_pos _)).le) hG,row_step _ hF,
      ← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,sum_range_succ',mul_add,← neg_mul]
    rfl

theorem sum_eraseRow {n j : ℕ} (hj : j ≤ n) (δ : Row) :
    (∑ i ∈ range n, eraseRow j δ i) = span n δ - δ j := by
  induction j generalizing n δ with
  | zero =>
    rw [span,sum_range_succ',add_sub_cancel_right]
    rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ',span_succ]
      change (∑ i ∈ range n, eraseRow j (rest δ) i) + δ 0 = _
      rw [ih (Nat.le_of_succ_le_succ hj)]
      unfold rest
      ring

end NonlinearEW.Positive
