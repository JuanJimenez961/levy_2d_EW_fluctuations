import NonlinearEW.PositiveConsistency

/-!
# A point mass at zero height

Each gap is integrated against Lebesgue measure on the positive axis
plus mass `a` at zero. Expanding at the first occurrence of the point
mass leaves ordinary gap measure to the left, and the same augmented
measure to the right.
-/
open MeasureTheory Set Finset Filter Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def heightLaw (a : ℝ≥0∞) : Measure ℝ :=
  volume.restrict (Ici 0) + a • Measure.dirac 0

def withZeros (a : ℝ≥0∞) (n : ℕ) := rowLaw ((heightLaw a).prod marks) n

instance heightLaw_sfinite (a : ℝ≥0∞) : SFinite (heightLaw a) := by unfold heightLaw; infer_instance
instance withZeros_sfinite (a : ℝ≥0∞) (n : ℕ) : SFinite (withZeros a n) := by
  unfold withZeros
  infer_instance

theorem heightLaw_ae (a : ℝ≥0∞) : ∀ᵐ x ∂heightLaw a, 0 ≤ x := by
  rw [heightLaw,ae_add_measure_iff]
  exact ⟨ae_restrict_mem measurableSet_Ici,Measure.ae_smul_measure (by simp) a⟩

theorem withZeros_ae (a : ℝ≥0∞) (n : ℕ) : ∀ᵐ p ∂withZeros a n, above n 0 p := by
  have h : ∀ᵐ z ∂(heightLaw a).prod marks, 0 ≤ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (heightLaw_ae _)
  filter_upwards [row_ae n h] with p hp
  exact above_iff.mpr hp

theorem withZeros_step (a : ℝ≥0∞) (n : ℕ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂withZeros a (n+1)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ p, F (push (x,y) p) ∂withZeros a n ∂marks ∂heightLaw a := by
  unfold withZeros
  rw [row_step _ hF,lintegral_prod _ (by fun_prop)]

def firstZero (a : ℝ≥0∞) (i j : ℕ) (F : Path → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ y, ∫⁻ q, F (paste i p (push (0,y) q)) ∂withZeros a j ∂marks ∂gaps i 0

theorem firstZero_zero (a : ℝ≥0∞) (j : ℕ) (F : Path → ℝ≥0∞) :
    firstZero a 0 j F = ∫⁻ y, ∫⁻ q, F (push (0,y) q) ∂withZeros a j ∂marks := by
  rw [firstZero,gaps_zero,lintegral_dirac]
  rfl

theorem firstZero_succ (a : ℝ≥0∞) (i j : ℕ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    firstZero a (i+1) j F =
      ∫⁻ x in Ici 0, ∫⁻ y, firstZero a i j (fun p => F (push (x,y) p)) ∂marks := by
  unfold firstZero
  rw [gaps_step _ _ (by fun_prop)]
  rfl

theorem withZeros_split (a : ℝ≥0∞) (n : ℕ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂withZeros a n) =
      (∫⁻ p, F p ∂gaps n 0) + a * ∑ i ∈ range n, firstZero a i (n-1-i) F := by
  induction n generalizing F with
  | zero => simp [withZeros,rowLaw,gaps_zero]; rfl
  | succ n ih =>
    let G (x y : ℝ) (p : Path) := F (push (x,y) p)
    let H (i : ℕ) (x y : ℝ) := firstZero a i (n-1-i) (G x y)
    have hm (x y : ℝ) : Measurable (G x y) := by unfold G; fun_prop
    have hH (i : ℕ) : Measurable (uncurry (H i)) := by unfold H G uncurry firstZero; fun_prop
    have hG (x : ℝ) : Measurable fun y => ∫⁻ p, G x y p ∂gaps n 0 := by unfold G; fun_prop
    have hG' : Measurable fun x => ∫⁻ y, ∫⁻ p, G x y p ∂gaps n 0 ∂marks := by unfold G; fun_prop
    have he (x : ℝ) :
        (∫⁻ y, ∫⁻ p, G x y p ∂withZeros a n ∂marks) =
          (∫⁻ y, ∫⁻ p, G x y p ∂gaps n 0 ∂marks) +
            a * ∑ i ∈ range n, ∫⁻ y, H i x y ∂marks := by
      have h (i : ℕ) : Measurable (H i x) := by unfold H G firstZero; fun_prop
      simp_rw [fun y => ih (hm x y)]
      rw [lintegral_add_left (hG x)]
      change _ + (∫⁻ y, a * ∑ i ∈ range n, H i x y ∂marks) = _
      rw [lintegral_const_mul _ (by exact Finset.measurable_fun_sum _ fun i _ => h i),
        lintegral_finsetSum _ (fun i _ => h i)]
    rw [withZeros_step _ _ hF,heightLaw,lintegral_add_measure,lintegral_smul_measure,
      smul_eq_mul,lintegral_dirac,gaps_step _ _ hF,sum_range_succ',firstZero_zero,
      Nat.add_sub_cancel,Nat.sub_zero]
    change (∫⁻ x in Ici 0, ∫⁻ y, ∫⁻ p, G x y p ∂withZeros a n ∂marks) + _ = _
    simp_rw [he]
    have hsum : Measurable fun x => ∑ i ∈ range n, ∫⁻ y, H i x y ∂marks :=
      Finset.measurable_fun_sum _ fun i _ => (hH i).lintegral_prod_right
    rw [lintegral_add_left hG',lintegral_const_mul _ hsum,
      lintegral_finsetSum _ (by intro i _; exact (hH i).lintegral_prod_right)]
    rw [add_assoc,← mul_add]
    have hh : (∑ i ∈ range n, firstZero a (i+1) (n-(i+1)) F) =
        ∑ i ∈ range n, ∫⁻ x in Ici 0, ∫⁻ y, H i x y ∂marks := by
      refine sum_congr rfl fun i hi => ?_
      rw [firstZero_succ _ _ _ hF,show n-(i+1)=n-1-i by omega]
    rw [hh]

end NonlinearEW.Positive
