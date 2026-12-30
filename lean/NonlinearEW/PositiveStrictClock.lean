import NonlinearEW.PositiveStrictMass

/-!
# Free time and the interval boundaries

Replacing the remaining times by consecutive gaps has Jacobian one.
With gaps bounded by `w`, only a piece of length at most `n*w` at the
left boundary can be lost from the integral over the latest time.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

theorem steps_volume (n : ℕ) (t : ℝ) {F : Row → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ u, F (eraseRow n (lengths n t u)) ∂rowLaw volume n) =
      ∫⁻ δ, F δ ∂rowLaw volume n := by
  induction n generalizing t F with
  | zero => simp [lengths, rowLaw]
  | succ n ih =>
    rw [row_step _ (by fun_prop),row_step _ hF]
    simp only [lengths,push_zero,rest_push,eraseRow_succ_push]
    have he (s : ℝ) :
        (∫⁻ u, F (push (t-s) (eraseRow n (lengths n s u))) ∂rowLaw volume n) =
          ∫⁻ δ, F (push (t-s) δ) ∂rowLaw volume n :=
      ih s (F := fun q => F (push (t-s) q)) (by fun_prop)
    simp_rw [he]
    exact lintegral_sub_left_eq_self (fun d => ∫⁻ δ, F (push d δ) ∂rowLaw volume n) t

theorem internal_volume (n : ℕ) (t : ℝ) {F : ℝ → Row → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ u, F (u 0) (internal n t u) ∂rowLaw volume (n+1)) =
      ∫⁻ s, ∫⁻ δ, F s δ ∂rowLaw volume n := by
  have hm : Measurable (fun u => F (u 0) (internal n t u)) :=
    hF.comp ((measurable_pi_apply 0).prodMk (measurable_internal n t))
  rw [row_step n hm]
  exact lintegral_congr fun s => steps_volume n s (measurable_section hF s)

def width (n : ℕ) (δ : Row) := ∑ i ∈ range n, δ i

@[fun_prop] theorem width_meas (n : ℕ) : Measurable (width n) :=
  Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i)

theorem width_internal (n : ℕ) (t : ℝ) (u : Row) :
    width n (internal n t u) = u 0 - u n := by
  unfold width
  rw [sum_congr rfl (g := innerGap u) (fun i hi => internal_eq t u (mem_range.mp hi))]
  exact Finset.sum_range_sub' u n

theorem width_le {w : ℝ} (h : ∀ i < n, δ i ≤ w) : width n δ ≤ n * w := by
  unfold width
  refine (sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))).trans_eq ?_
  simp

theorem width_nonneg (h : ∀ i < n, 0 < δ i) : 0 ≤ width n δ :=
  sum_nonneg fun i hi => (h i (mem_range.mp hi)).le

theorem cell_decreasing (h : ∀ i < n, 0 < innerGap u i)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) : u j ≤ u i := by
  induction hi with
  | refl => exact le_rfl
  | @step j hij ih =>
    exact (sub_pos.mp (h j hj)).le.trans (ih (Nat.le_of_lt hj))

theorem withinCell_iff (h : ∀ i < n, 0 < innerGap u i) (l r t : ℝ) :
    withinCell (n+1) l r u ↔ u 0 ∈ Set.Ioo (l + width n (internal n t u)) r := by
  rw [width_internal]
  constructor
  · intro hp
    exact ⟨by linarith [(hp n (Nat.lt_succ_self _)).1],(hp 0 (Nat.succ_pos _)).2⟩
  · rintro ⟨hl,hr⟩ i hi
    exact ⟨(show l < u n by linarith).trans_le (cell_decreasing h (Nat.le_of_lt_succ hi) le_rfl),
      (cell_decreasing h (Nat.zero_le i) (Nat.le_of_lt_succ hi)).trans_lt hr⟩

theorem withinCell.descending (hc : withinCell (n+1) l r u)
    (h : ∀ i < n, 0 < innerGap u i) (hl : 0 ≤ l) (hr : r ≤ t) :
    descending (n+1) t u := by
  have h' : ∀ i < n+1, 0 < u i := fun i hi => hl.trans_lt (hc i hi).1
  have ht : u 0 < t := (hc 0 (Nat.succ_pos _)).2.trans_le hr
  clear hc hl hr
  induction n generalizing u t with
  | zero => exact ⟨⟨h' 0 (by decide),ht⟩,trivial⟩
  | succ n ih =>
    exact ⟨⟨h' _ (Nat.succ_pos _),ht⟩,ih (u := rest u)
      (fun i hi => h _ (Nat.succ_lt_succ hi)) (fun i hi => h' _ (Nat.succ_lt_succ hi))
      (sub_pos.mp (h 0 (Nat.succ_pos _)))⟩

theorem retained.descending (hc : retained n τ M b l r u v)
    (hl : 0 ≤ l) (hr : r ≤ t) : descending (n+1) t u :=
  hc.1.descending (fun i hi => (hc.2.gaps i hi).1) hl hr

theorem cell_meas (k : ℕ) (l r : ℝ) : MeasurableSet {u | withinCell k l r u} := by
  simp only [withinCell,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply i) measurableSet_Ioo


def cellIntegral (n : ℕ) (t l r : ℝ) (F : ℝ → ℝ≥0∞) (D : Row → ℝ≥0∞) :=
  ∫⁻ u, {p | withinCell (n+1) l r p}.indicator
    (fun p => F (p 0) * D (internal n t p)) u ∂times (n+1) t

variable {D : Row → ℝ≥0∞} {F : ℝ → ℝ≥0∞} {w : ℝ}

theorem cellIntegral_eq (hl : 0 ≤ l) (hr : r ≤ t)
    (hF : Measurable F) (hD : Measurable D)
    (hd : ∀ δ, D δ ≠ 0 → ∀ i < n, 0 < δ i) :
    cellIntegral n t l r F D =
      ∫⁻ δ, (∫⁻ s in Set.Ioo (l + width n δ) r, F s) * D δ ∂rowLaw volume n := by
  let G (s : ℝ) (δ : Row) :=
    (Set.Ioo (l+width n δ) r).indicator F s * D δ
  have hm : Measurable (uncurry G) := by
    have he : uncurry G = (fun a : ℝ × Row =>
        {a | a.1 ∈ Set.Ioo (l+width n a.2) r}.indicator
          (fun a => F a.1) a * D a.2) := rfl
    rw [he]
    exact ((hF.comp measurable_fst).indicator
      ((measurableSet_lt (measurable_const.add ((width_meas n).comp measurable_snd)) measurable_fst).inter
       (measurableSet_lt measurable_fst measurable_const))).mul (hD.comp measurable_snd)
  unfold cellIntegral times
  rw [← lintegral_indicator (show MeasurableSet {u | descending (n+1) t u} from
    measurable_descending (n+1) measurable_const measurable_id)]
  refine Eq.trans ?_ ((internal_volume n t hm).trans
    ((lintegral_lintegral_swap hm.aemeasurable).trans ?_))
  · refine lintegral_congr fun u => ?_
    by_cases hu : D (internal n t u) = 0
    · simp [G,indicator,hu]
    have hh : ∀ i < n, 0 < innerGap u i := fun i hi =>
      (internal_eq t u hi) ▸ hd _ hu i hi
    have he := withinCell_iff hh l r t
    by_cases hc : withinCell (n+1) l r u
    · simp [G,hc,hc.descending hh hl hr,he.mp hc]
    · simp only [G,indicator_of_notMem (mt he.mpr hc),zero_mul]
      simp [indicator,hc]
  · refine lintegral_congr fun δ => ?_
    rw [← lintegral_indicator measurableSet_Ioo,
      ← lintegral_mul_const _ (hF.indicator measurableSet_Ioo)]

theorem cellIntegral_bounds (hl : 0 ≤ l) (hr : r ≤ t)
    (hF : Measurable F) (hD : Measurable D)
    (hd : ∀ δ, D δ ≠ 0 → ∀ i < n, δ i ∈ Set.Ioc 0 w) :
    (∫⁻ s in Set.Ioo (l + n*w) r, F s) * (∫⁻ δ, D δ ∂rowLaw volume n) ≤
        cellIntegral n t l r F D ∧
      cellIntegral n t l r F D ≤
        (∫⁻ s in Set.Ioo l r, F s) * ∫⁻ δ, D δ ∂rowLaw volume n := by
  rw [cellIntegral_eq hl hr hF hD (fun δ hδ i hi => (hd δ hδ i hi).1),
    ← lintegral_const_mul _ hD, ← lintegral_const_mul (∫⁻ s in Set.Ioo l r, F s) hD]
  constructor
  · refine lintegral_mono fun δ => ?_
    by_cases hδ : D δ = 0
    · simp [hδ]
    exact mul_le_mul_left (lintegral_mono_set (Set.Ioo_subset_Ioo_left
      (add_le_add_right (width_le (fun i hi => (hd δ hδ i hi).2)) l))) _
  · refine lintegral_mono fun δ => ?_
    by_cases hδ : D δ = 0
    · simp [hδ]
    exact mul_le_mul_left (lintegral_mono_set (Set.Ioo_subset_Ioo_left
      (le_add_of_nonneg_right (width_nonneg (fun i hi => (hd δ hδ i hi).1))))) _

end NonlinearEW.Positive
