import NonlinearEW.PositiveBridgeChoice

/-! # Dropping a single crossing inequality in a chain with one fixed endpoint -/
open MeasureTheory Function Finset Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

/-- A fixed chain on the left and a nonempty free chain on the right.
The row of gaps omits the one crossing the cut. -/
def cutBlocks (n j : ℕ) (x y : Row) :=
  pointIndicator j x y * freeIndicator (n-j) (suffixRow j x) (suffixRow j y)

@[fun_prop] theorem measurable_cutBlocks {A : Type} [MeasurableSpace A]
    (n j : ℕ) {x y : A → Row} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => cutBlocks n j (x a) (y a) := by
  unfold cutBlocks
  fun_prop

theorem cutBlocks_integral {n j : ℕ} (hj : j ≤ n) (a : ℝ≥0∞) :
    (∫⁻ y, ∫⁻ x, cutBlocks n j x y ∂rowLaw (heightLaw a) n ∂rowLaw marks (n+1)) =
      augmentedFixed a j * augmentedFree a (n-j) := by
  let φ (y : Row) := ∫⁻ x, pointIndicator j x y ∂rowLaw (heightLaw a) j
  let ψ (y : Row) := ∫⁻ x, freeIndicator (n-j) x y ∂rowLaw (heightLaw a) (n-j)
  have hm : Measurable φ := by unfold φ; fun_prop
  have hn : Measurable ψ := by unfold ψ; fun_prop
  have he (y : Row) : (∫⁻ x, cutBlocks n j x y ∂rowLaw (heightLaw a) n) =
      φ y * ψ (suffixRow j y) := by
    unfold cutBlocks
    rw [← show rowLaw (heightLaw a) (j+(n-j)) = rowLaw (heightLaw a) n by
      rw [Nat.add_sub_of_le hj]]
    exact row_split (F := fun x => pointIndicator j x y)
      (G := fun x => freeIndicator (n-j) x (suffixRow j y))
        (by fun_prop) (by fun_prop) (fun x x' => pointIndicator_left j x x' y)
  simp_rw [he]
  rw [← show rowLaw marks (j+(n-j+1)) = rowLaw marks (n+1) by
    rw [← Nat.add_assoc,Nat.add_sub_of_le hj]]
  rw [row_split hm hn (fun y y' => by unfold φ; simp_rw [pointIndicator_right])]
  unfold φ ψ
  rw [pointIndicator_integral,freeIndicator_integral]

theorem insert_zero_eq (j : ℕ) (x y : Row) :
    zipRow (insertRow j 0 x) y = paste j (zipRow x y)
      (push (0,y j) (zipRow (suffixRow j x) (rest (suffixRow j y)))) := by
  funext i
  rcases lt_or_ge i j with h|h
  · rw [paste_left h]
    simp [zipRow,insertRow_apply,h]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [paste_right]
  cases i with
  | zero => simp [zipRow]
  | succ i => simp [zipRow,insertRow_apply,push,suffixRow,rest]

theorem cutBlocks_eq {n j : ℕ} (hj : j ≤ n) {x : Row} (hx : ∀ i < n, 0 ≤ x i) (y : Row) :
    pointIndicator (n+1) (insertRow j 0 x) y = cutBlocks n j x y := by
  have hp : above j 0 (zipRow x y) := above_iff.mpr
    (fun i hi => hx i (hi.trans_le hj))
  have hq : above (n-j) 0 (zipRow (suffixRow j x) (rest (suffixRow j y))) :=
    above_iff.mpr (fun i hi => hx (j+i) (by omega))
  have he := startIndicator_split hp hq 0 (y j)
  rw [Nat.add_sub_of_le hj,← insert_zero_eq] at he
  exact he

theorem point_cut {n j : ℕ} (hj : j ≤ n) {x : Row} (hx : ∀ i < n+1, 0 ≤ x i) (y : Row) :
    pointIndicator (n+1) x y ≤ cutBlocks n j (eraseRow j x) y := by
  have hl : ∀ i < n, 0 ≤ eraseRow j x i := by
    intro i hi
    rw [eraseRow_apply]
    split <;> exact hx _ (by omega)
  have hp : above (n+1) 0 (zipRow x y) := above_iff.mpr hx
  by_cases h : 0 ≤ best (n+1) (push (0,0) (zipRow x y))
  · rw [← cutBlocks_eq hj hl y]
    refine le_of_eq (Eq.trans (show pointIndicator (n+1) x y = 1 from
      by rw [pointIndicator,startIndicator,hit,ite_eq_left h]) ?_)
    symm
    refine pointIndicator_lower ?_ ((fixed_iff _ _ hp).mp h)
    intro i hi
    by_cases hij : i = j
    · subst i
      simp [zipRow,hx j hi]
    have he : insertRow j 0 (eraseRow j x) i = x i := by
      conv_rhs => rw [← insert_eraseRow j x]
      simp only [insertRow_apply,ite_eq_right hij]
    exact ⟨he.symm ▸ hx i hi,he.le,rfl⟩
  · rw [pointIndicator,startIndicator,hit,ite_eq_right h]
    exact bot_le

theorem erase_heightRow (j : ℕ) (τ : ℝ) (δ E : Row) :
    eraseRow j (heightRow τ δ E) = heightRow τ (eraseRow j δ) (eraseRow j E) := by
  funext i
  simp only [heightRow,eraseRow_apply]
  split <;> rfl

theorem cut_mass {α : ℝ} (ha : α < 2) (κ M : ℝ) {n j : ℕ} (hj : j ≤ n) (δ : Row) :
    blockMass (n+1) (n+1) α κ M (pointIndicator (n+1)) δ ≤
      ENNReal.ofReal (δ j)⁻¹ * blockMass (n+1) n α κ M (cutBlocks n j) (eraseRow j δ) := by
  unfold blockMass
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun v => ?_
  rw [reciprocal_erase hj,← mul_assoc,← mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← row_erase hj (F := fun E => cutBlocks n j
    (heightRow (2-α) (eraseRow j δ) E) (verticalRow (2-α) M v)) (by fun_prop)]
  refine lintegral_mono fun E => ?_
  rw [← erase_heightRow]
  exact point_cut hj (fun _ _ => mul_nonneg (sub_nonneg.mpr ha.le) (le_max_left _ _)) _

end NonlinearEW.Positive
