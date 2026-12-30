import NonlinearEW.PositiveLaw

/-!
# Disintegration by a smallest intervening gap

We split the path into the entries before the chosen gap, the gap with
its next weight, and all subsequent entries. A strict inequality is used
when an earlier gap competes with the minimum, so no ties are double counted.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def splitAt (i j : ℕ) (F : Path → ℝ≥0∞) (b : ℝ) :=
  ∫⁻ p, ∫⁻ y, ∫⁻ q, F (paste i p (push (b,y) q)) ∂gaps j b ∂marks ∂gaps i b

theorem measurable_splitAt {X : Type} [MeasurableSpace X] (i j : ℕ)
    {F : X → Path → ℝ≥0∞} {b : X → ℝ} (hb : Measurable b)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun x => splitAt i j (F x) (b x) := by
  unfold splitAt
  apply measurable_gaps i hb
  unfold Function.uncurry
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  apply measurable_gaps j (by fun_prop)
  unfold Function.uncurry
  exact hF.comp (show Measurable (fun a : ((X × Path) × ℝ) × Path =>
    (a.1.1.1, paste i a.1.1.2 (push (b a.1.1.1, a.1.2) a.2))) by fun_prop)

theorem splitAt_zero (j : ℕ) (F : Path → ℝ≥0∞) (b : ℝ) :
    splitAt 0 j F b = ∫⁻ y, ∫⁻ q, F (push (b,y) q) ∂gaps j b ∂marks := by
  rw [splitAt, gaps_zero, lintegral_dirac]
  rfl

theorem splitAt_succ (i j : ℕ) {F : Path → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    splitAt (i+1) j F b =
      ∫⁻ x in Ici b, ∫⁻ y, splitAt i j (fun q => F (push (x,y) q)) b ∂marks := by
  unfold splitAt
  rw [gaps_step i b]
  · rfl
  · apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop

theorem splitAt_cutoff {i j n : ℕ} (hn : i + (j+1) = n)
    (x b : ℝ) (F : Path → ℝ≥0∞) :
    splitAt i j ({q | above n x q}ᶜ.indicator F) b =
      if b < x then splitAt i j F b else 0 := by
  subst n
  have hEq : splitAt i j ({q | above (i + (j+1)) x q}ᶜ.indicator F) b =
      splitAt i j (fun p => if b < x then F p else 0) b := by
    refine lintegral_congr_ae ?_
    filter_upwards [gaps_ae i b] with p hp
    refine lintegral_congr fun y => lintegral_congr_ae ?_
    filter_upwards [gaps_ae j b] with q hq
    have he : above (i + (j+1)) x (paste i p (push (b,y) q)) ↔ x ≤ b := by
      rw [above_paste, above, push_zero, rest_push]
      exact ⟨fun h => h.2.1, fun h => ⟨above_mono hp h, h, above_mono hq h⟩⟩
    by_cases h : b < x
    · exact (Set.indicator_of_mem (show paste i p (push (b,y) q) ∈ {q | above _ x q}ᶜ
        from fun hx => h.not_ge (he.mp hx)) F).trans (ite_eq_left h).symm
    · exact (Set.indicator_of_notMem (show paste i p (push (b,y) q) ∉ {q | above _ x q}ᶜ
        from not_not.mpr (he.mpr (not_lt.mp h))) F).trans (ite_eq_right h).symm
  rw [hEq]
  by_cases h : b < x <;> simp [h, splitAt]

private def part (i j : ℕ) (t : ℝ) (F : Path → ℝ≥0∞) (x y : ℝ) :=
  ∫⁻ b in Ici t, if b < x then splitAt i j (fun q => F (push (x,y) q)) b else 0

private theorem measurable_part (i j : ℕ) (t : ℝ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    Measurable (Function.uncurry (part i j t F)) := by
  unfold part Function.uncurry
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
  apply measurable_splitAt i j (by fun_prop)
  unfold Function.uncurry
  fun_prop

private theorem integrate_part (i j : ℕ) (t : ℝ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in Ici t, ∫⁻ y, part i j t F x y ∂marks) =
      ∫⁻ b in Ici t, splitAt (i+1) j F b := by
  simp_rw [splitAt_succ i j hF]
  apply ordered_swap marks t (F := fun x y b => splitAt i j (fun q => F (push (x,y) q)) b)
  apply measurable_splitAt i j (by fun_prop)
  unfold Function.uncurry
  fun_prop

private theorem section_measurable {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (x : ℝ) : Measurable (G x) :=
  hG.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop)

theorem integrate_split (n : ℕ) (t : ℝ) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂gaps (n+1) t) =
      ∑ i ∈ Finset.range (n+1), ∫⁻ b in Ici t, splitAt i (n-i) F b := by
  induction n generalizing F with
  | zero =>
    rw [gaps_step _ _ hF]
    simp [splitAt_zero, gaps_zero]
  | succ n ih =>
    let head := fun x y : ℝ => ∫⁻ q, F (push (x,y) q) ∂gaps (n+1) x
    have hhead : Measurable (Function.uncurry head) := by
      unfold head Function.uncurry
      apply measurable_gaps _ (by fun_prop)
      unfold Function.uncurry
      fun_prop
    have hexp (x : ℝ) (hx : t ≤ x) (y : ℝ) :
        (∫⁻ q, F (push (x,y) q) ∂gaps (n+1) t) =
        head x y + ∑ i ∈ Finset.range (n+1), part i (n-i) t F x y := by
      rw [gaps_partition hx]
      have hfy : Measurable (fun q => F (push (x,y) q)) := by fun_prop
      rw [ih (hfy.indicator (measurable_above _ _).compl)]
      refine congrArg (head x y + ·) (Finset.sum_congr rfl ?_)
      intro i hi
      have he : i + (n-i+1) = n+1 := by have := Finset.mem_range.mp hi; omega
      simp only [part, splitAt_cutoff he]
    rw [gaps_step _ _ hF, Finset.sum_range_succ', add_comm (∑ _i ∈ _, _)]
    calc
      _ = ∫⁻ x in Ici t, (∫⁻ y, head x y ∂marks) +
          ∑ i ∈ Finset.range (n+1), ∫⁻ y, part i (n-i) t F x y ∂marks := by
        refine setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
        have hm : Measurable (head x) := section_measurable hhead x
        have hm' (i : ℕ) : Measurable (part i (n-i) t F x) :=
          section_measurable (measurable_part i (n-i) t hF) x
        rw [← lintegral_finsetSum (Finset.range (n+1)) (f := fun i => part i (n-i) t F x)
          (fun i _ => hm' i)]
        rw [← lintegral_add_left hm]
        exact lintegral_congr fun y => hexp x hx y
      _ = _ := by
        rw [lintegral_add_left hhead.lintegral_prod_right,
          lintegral_finsetSum _ (fun i _ => (measurable_part i (n-i) t hF).lintegral_prod_right)]
        simp only [integrate_part _ _ _ hF, splitAt_zero, tsub_zero, Nat.succ_sub_succ_eq_sub]
        rfl

end NonlinearEW.Positive
