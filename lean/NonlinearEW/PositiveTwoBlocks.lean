import NonlinearEW.PositiveRowOrder
import NonlinearEW.PositiveChainMass

/-! # Product decomposition of two independently anchored chains -/
open MeasureTheory Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem row_split {X : Type} [Zero X] [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {i j : ℕ} {F G : (ℕ → X) → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ p q, F (paste i p q) = F p) :
    (∫⁻ x, F x * G (suffixRow i x) ∂rowLaw μ (i+j)) =
      (∫⁻ x, F x ∂rowLaw μ i) * (∫⁻ x, G x ∂rowLaw μ j) := by
  rw [row_paste i j (by fun_prop)]
  simp_rw [h,suffix_paste,lintegral_const_mul _ hG]
  rw [lintegral_mul_const _ hF]

theorem pointIndicator_paste (j : ℕ) (x x' y y' : Row) :
    pointIndicator j (paste j x x') (paste j y y') = pointIndicator j x y := by
  refine startIndicator_congr ?_ _
  intro i hi
  simp only [zipRow,paste_left hi]

theorem pointIndicator_left (j : ℕ) (x x' y : Row) :
    pointIndicator j (paste j x x') y = pointIndicator j x y := by
  refine startIndicator_congr ?_ _
  intro i hi
  simp only [zipRow,paste_left hi]

theorem pointIndicator_right (j : ℕ) (x y y' : Row) :
    pointIndicator j x (paste j y y') = pointIndicator j x y := by
  refine startIndicator_congr ?_ _
  intro i hi
  simp only [zipRow,paste_left hi]

def twoBlocks (n j : ℕ) (x y : Row) :=
  pointIndicator j x y * pointIndicator (n-j) (reversed (n-j) (suffixRow j x))
    (reversed (n-j) (suffixRow j y))

@[fun_prop] theorem measurable_twoBlocks {A : Type} [MeasurableSpace A]
    (n j : ℕ) {x y : A → Row} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => twoBlocks n j (x a) (y a) := by
  unfold twoBlocks
  fun_prop

theorem twoBlocks_integral {n j : ℕ} (hj : j ≤ n) (a : ℝ≥0∞) :
    (∫⁻ y, ∫⁻ x, twoBlocks n j x y ∂rowLaw (heightLaw a) n ∂rowLaw marks n) =
      augmentedFixed a j * augmentedFixed a (n-j) := by
  let φ (i : ℕ) (y : Row) := ∫⁻ x, pointIndicator i x y ∂rowLaw (heightLaw a) i
  have hm (i : ℕ) : Measurable (φ i) := by unfold φ; fun_prop
  have he (y : Row) : (∫⁻ x, twoBlocks n j x y ∂rowLaw (heightLaw a) n) =
      φ j y * φ (n-j) (reversed (n-j) (suffixRow j y)) := by
    unfold twoBlocks
    rw [← show rowLaw (heightLaw a) (j+(n-j)) = rowLaw (heightLaw a) n by
      rw [Nat.add_sub_of_le hj]]
    rw [row_split (F := fun x => pointIndicator j x y)
      (G := fun x => pointIndicator (n-j) (reversed (n-j) x) (reversed (n-j) (suffixRow j y)))
        (by fun_prop) (by fun_prop) (fun x x' => pointIndicator_left j x x' y)]
    rw [row_reverse (n-j) (F := fun x => pointIndicator (n-j) x (reversed (n-j) (suffixRow j y)))
      (by fun_prop)]
  simp_rw [he]
  rw [← show rowLaw marks (j+(n-j)) = rowLaw marks n by rw [Nat.add_sub_of_le hj]]
  rw [row_split (F := φ j) (G := fun y => φ (n-j) (reversed (n-j) y))
      (hm j) ((hm _).comp (measurable_reversed _)) (fun y y' => by
        unfold φ
        simp_rw [pointIndicator_right])]
  rw [row_reverse (n-j) (F := φ (n-j)) (hm _)]
  unfold φ
  rw [pointIndicator_integral,pointIndicator_integral]

theorem lower_gaps {n : ℕ} {p q : Path}
    (h : ∀ i < n, (q i).1 ≤ (p i).1 ∧ (q i).2 = (p i).2) (s : Bits) :
    incoming n q s ≤ incoming n p s ∧ cost n p s ≤ cost n q s := by
  induction n generalizing p q s with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨hi,hc⟩ := ih (p := rest p) (q := rest q)
      (fun i h' => h (i+1) (Nat.succ_lt_succ h')) (rest s)
    obtain ⟨hg,hw⟩ := h 0 (Nat.succ_pos _)
    rw [incoming,incoming,cost,cost,hw]
    split_ifs
    · exact ⟨hg,add_le_add hc (sub_le_sub_left hi _)⟩
    · exact ⟨min_le_min hg hi,add_le_add_left hc _⟩
    · exact ⟨le_rfl,add_le_add_left hc _⟩

theorem pointIndicator_lower {n : ℕ} {p : Path} {x y : Row}
    (h : ∀ i < n, 0 ≤ x i ∧ x i ≤ (p i).1 ∧ y i = (p i).2)
    (hp : ∀ s, 0 ≤ pinned n p s) : pointIndicator n x y = 1 := by
  have ha : above n 0 (zipRow x y) := above_iff.mpr (fun i hi => (h i hi).1)
  have hv : 0 ≤ best n (push (0,0) (zipRow x y)) := by
    apply (fixed_iff _ _ ha).mpr
    intro s
    obtain ⟨hi,hc⟩ := lower_gaps (p := p) (q := zipRow x y)
      (fun i hi => (h i hi).2) s
    exact (hp s).trans (sub_le_sub hc hi)
  rw [pointIndicator,startIndicator,hit,ite_eq_left hv]

theorem twoBlocks_valid {n j : ℕ} (hj : j ≤ n) {p : Path}
    (hmin : ∀ i ≤ n, (p j).1 ≤ (p i).1)
    (h : valid (score .bridge n p) (range n)) {x y : Row}
    (hl : ∀ i < n, 0 ≤ x i ∧ x i ≤ (eraseRow j p i).1 ∧ y i = (p i).2) :
    twoBlocks n j x y = 1 := by
  obtain ⟨hp,hq⟩ := bridge_valid hj hmin h
  unfold twoBlocks
  rw [pointIndicator_lower _ hp,pointIndicator_lower _ hq,one_mul]
  · intro i hi
    have hl' := hl (j+(n-j-1-i)) (by omega)
    simp only [eraseRow_apply,ite_eq_right (show ¬ j + (n-j-1-i) < j by omega)] at hl'
    simp only [mirror,zipRow,reversed,ite_eq_left hi,suffixRow,← Nat.add_assoc]
    exact hl'
  · intro i hi
    simpa only [eraseRow_apply,ite_eq_left hi] using hl i (by omega)

end NonlinearEW.Positive
