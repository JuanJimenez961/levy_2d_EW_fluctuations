import NonlinearEW.PositiveRows

/-!
# Replacing ordered times by all but one of the gaps

Dropping the total-length constraint gives a product measure on a box.
The inequality holds for every nonnegative measurable integrand, with
any choice of omitted gap. The proof uses one-dimensional translations
and Fubini.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def eraseRow {X : Type} : ℕ → (ℕ → X) → ℕ → X
  | 0, p => rest p
  | j+1, p => push (p 0) (eraseRow j (rest p))

@[fun_prop] theorem measurable_eraseRow {X : Type} [MeasurableSpace X] (j : ℕ) :
    Measurable (eraseRow (X := X) j) := by
  induction j with
  | zero => exact measurable_row_rest
  | succ j ih =>
    exact measurable_row_push (measurable_pi_apply 0) (ih.comp measurable_row_rest)

@[simp] theorem eraseRow_zero_push {X : Type} (x : X) (p : ℕ → X) :
    eraseRow 0 (push x p) = p := rfl

@[simp] theorem eraseRow_succ_push {X : Type} (x : X) (p : ℕ → X) (j : ℕ) :
    eraseRow (j+1) (push x p) = push x (eraseRow j p) := rfl

theorem reflect_interval (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ioo 0 t, f (t-s)) = ∫⁻ d in Ioo 0 t, f d := by
  have h := (Measure.measurePreserving_sub_left volume t).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := t))
  have he : (fun s => t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he] at h
  exact h.lintegral_comp hf

theorem triangle_integral_le (T : ℝ) {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ t in Ioo 0 T, ∫⁻ s in Ioo 0 t, F (t-s) s) ≤
      ∫⁻ d in Ioo 0 T, ∫⁻ s in Ioo 0 T, F d s := by
  let G := fun t s : ℝ => if s < t then F (t-s) s else 0
  have hg : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (hF.comp (show Measurable (fun p : ℝ × ℝ => (p.1-p.2,p.2)) by fun_prop)) measurable_const
  have lift (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (∫⁻ s in Ioo 0 t, F (t-s) s) = ∫⁻ s in Ioo 0 T, G t s := by
    have h : G t = (Iio t).indicator (fun s => F (t-s) s) := by
      funext s
      simp only [G,Set.indicator,mem_Iio]
    rw [h, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left ht.2.le]
  rw [setLIntegral_congr_fun measurableSet_Ioo lift, lintegral_lintegral_swap hg.aemeasurable,
    lintegral_lintegral_swap hF.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have h : (fun t => G t s) = (Ioi s).indicator (fun t => F (t-s) s) := by
    funext t
    simp only [G,Set.indicator,mem_Ioi]
  have hm := (measurePreserving_sub_right volume s).restrict_preimage
    (measurableSet_Ioo (a := 0) (b := T))
  have hf : Measurable (fun d => F d s) :=
    hF.comp (show Measurable (fun d : ℝ => (d,s)) by fun_prop)
  rw [h, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    ← hm.lintegral_comp hf]
  apply lintegral_mono_set
  rintro t ⟨(h₁ : s < t),-,h₂⟩
  exact ⟨sub_pos.mpr h₁, by linarith [hs.1]⟩

def box (n : ℕ) (T : ℝ) := rowLaw (volume.restrict (Ioo 0 T)) n

instance (n : ℕ) (T : ℝ) : SFinite (box n T) := by unfold box; infer_instance

theorem integrated_clock_le (n : ℕ) (T : ℝ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in Ioo 0 T, ∫⁻ u, F (lengths n t u) ∂times n t) ≤
      ∫⁻ p, F p ∂box (n+1) T := by
  induction n generalizing F with
  | zero =>
    rw [box, row_step _ hF]
    simp [lengths, rowLaw, times_zero]
  | succ n ih =>
    let G := fun d s : ℝ => ∫⁻ u, F (push d (lengths n s u)) ∂times n s
    have hG : Measurable (Function.uncurry G) := by
      unfold G Function.uncurry
      apply measurable_times n measurable_snd
      unfold Function.uncurry
      fun_prop
    have he (t : ℝ) :
        (∫⁻ u, F (lengths (n+1) t u) ∂times (n+1) t) =
        ∫⁻ s in Ioo 0 t, G (t-s) s := by
      rw [times_step _ _ (by fun_prop)]
      rfl
    simp_rw [he]
    apply (triangle_integral_le T hG).trans
    rw [box, row_step _ hF]
    refine setLIntegral_mono' measurableSet_Ioo fun d _ => ?_
    exact ih (F := fun p => F (push d p)) (by fun_prop)

theorem erase_clock_le {n j : ℕ} (hj : j ≤ n) {t T : ℝ} (ht : t ≤ T)
    {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F (eraseRow j (lengths n t u)) ∂times n t) ≤
      ∫⁻ p, F p ∂box n T := by
  induction n generalizing j t F with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj, times_zero, box, rowLaw]
    simp [lengths]
  | succ n ih =>
    rw [times_step _ _ (by fun_prop)]
    cases j with
    | zero =>
      simp only [lengths, push_zero, rest_push, eraseRow_zero_push]
      exact (lintegral_mono_set (Ioo_subset_Ioo le_rfl ht)).trans (integrated_clock_le n T hF)
    | succ j =>
      simp only [lengths, push_zero, rest_push, eraseRow_succ_push]
      let G := fun d => ∫⁻ p, F (push d p) ∂box n T
      have hm : Measurable G := by
        apply Measurable.lintegral_prod_right
        unfold Function.uncurry
        fun_prop
      have h : (∫⁻ s in Ioo 0 t, G (t-s)) ≤ ∫⁻ p, F p ∂box (n+1) T := by
        rw [reflect_interval t hm, box, row_step _ hF]
        exact lintegral_mono_set (Ioo_subset_Ioo le_rfl ht)
      refine LE.le.trans (setLIntegral_mono' measurableSet_Ioo ?_) h
      intro s hs
      exact ih (Nat.le_of_succ_le_succ hj) (hs.2.le.trans ht)
        (F := fun p => F (push (t-s) p)) (by fun_prop)

theorem free_clock_le (n : ℕ) {t T : ℝ} (ht : t ≤ T) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F (eraseRow n (rest (lengths (n+1) t u))) ∂times (n+1) t) ≤
      ENNReal.ofReal T * ∫⁻ p, F p ∂box n T := by
  rw [times_step _ _ (by fun_prop)]
  simp only [lengths, push_zero, rest_push]
  rw [mul_comm, ← sub_zero T, ← Real.volume_Ioo, ← setLIntegral_const]
  apply LE.le.trans (lintegral_mono_set (Ioo_subset_Ioo le_rfl ht))
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  simpa only [sub_zero] using erase_clock_le (le_refl n) hs.2.le hF

end NonlinearEW.Positive
