import NonlinearEW.PositiveRestricted

/-!
# Integrating the strict retention over the grid
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}

variable {m J : ℕ} {F G : Row → Row → ℝ≥0∞}

theorem dataMass_mono (n : ℕ) (α κ M t : ℝ) (h : ∀ u v, F u v ≤ G u v) :
    dataMass n α κ M t F ≤ dataMass n α κ M t G :=
  lintegral_mono fun u => lintegral_mono fun v => mul_le_mul_right (h u v) _

theorem dataMass_add (n : ℕ) (α κ M t : ℝ) (hG : Measurable (uncurry G)) :
    dataMass n α κ M t (fun u v => F u v + G u v) =
      dataMass n α κ M t F + dataMass n α κ M t G := by
  have hm : Measurable (uncurry (fun u v => shape .free (n+1) t u * physical (n+1) v * G u v)) :=
    Measurable.mul (by fun_prop) hG
  unfold dataMass
  rw [← lintegral_add_right _ hm.lintegral_prod_right]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_add_right _ (measurable_section hm u)]
  exact lintegral_congr fun v => mul_add ..

theorem dataMass_const (n : ℕ) (α κ M t : ℝ) (hF : Measurable (uncurry F)) (c : ℝ≥0∞) :
    dataMass n α κ M t (fun u v => F u v * c) = dataMass n α κ M t F * c := by
  have hm : Measurable (uncurry (fun u v => shape .free (n+1) t u * physical (n+1) v * F u v)) :=
    Measurable.mul (by fun_prop) hF
  unfold dataMass
  rw [← lintegral_mul_const _ hm.lintegral_prod_right]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_mul_const _ (measurable_section hm u)]
  exact lintegral_congr fun v => (mul_assoc ..).symm

theorem dataMass_sum (n : ℕ) (α κ M t : ℝ) {F : Fin J → Row → Row → ℝ≥0∞}
    (hF : ∀ j, Measurable (uncurry (F j))) :
    dataMass n α κ M t (fun u v => ∑ j, F j u v) =
      ∑ j, dataMass n α κ M t (F j) := by
  have hm (j : Fin J) :
      Measurable (uncurry (fun u v => shape .free (n+1) t u * physical (n+1) v * F j u v)) :=
    Measurable.mul (by fun_prop) (hF j)
  unfold dataMass
  rw [← lintegral_finsetSum _ (fun j _ => (hm j).lintegral_prod_right)]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_finsetSum _ (fun j _ => measurable_section (hm j) u)]
  exact lintegral_congr fun v => Finset.mul_sum ..

def Kept (n m J : ℕ) (τ M t b : ℝ) (u v : Row) :=
  n < m ∧ ∃ j : Fin J, retained n τ M b (leftTime t j) (rightTime t j) u v

def keep (n m J : ℕ) (τ M t b : ℝ) (u v : Row) :=
  {v | Kept n m J τ M t b u v}.indicator (fun _ => (1:ℝ≥0∞)) v

@[fun_prop] theorem keep_meas {A : Type} [MeasurableSpace A] (n m J : ℕ) (τ M t b : ℝ)
    {u v : A → Row} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun q => keep n m J τ M t b (u q) (v q) := by
  refine measurable_const.indicator (show MeasurableSet {q | Kept n m J τ M t b (u q) (v q)} from ?_)
  by_cases h : n < m
  · simp only [Kept,h,true_and,ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_retained _ _ _ _ _ _ hu hv
  · simp [Kept,h]

theorem keep_sum (ht : 0 ≤ t) (hn : n < m) (J : ℕ) (τ M b : ℝ) (u v : Row) :
    keep n m J τ M t b u v =
      ∑ j : Fin J, retention n τ M b (leftTime t j) (rightTime t j) u v := by
  by_cases he : ∃ j : Fin J, retained n τ M b (leftTime t j) (rightTime t j) u v
  · rw [keep,indicator_of_mem (show Kept n m J τ M t b u v from ⟨hn,he⟩)]
    obtain ⟨j,hj⟩ := he
    rw [sum_eq_single_of_mem j (mem_univ _),retention,indicator_of_mem hj]
    intro i _ hi
    exact indicator_of_notMem (show ¬retained n τ M b (leftTime t i) (rightTime t i) u v from
      fun h => Set.disjoint_left.mp (segments_disjoint ht J hi)
        (h.1 0 (Nat.succ_pos _)) (hj.1 0 (Nat.succ_pos _))) _
  · rw [keep,indicator_of_notMem (show ¬Kept n m J τ M t b u v from fun h => he h.2)]
    exact (sum_eq_zero fun i _ => indicator_of_notMem
      (show ¬retained n τ M b (leftTime t i) (rightTime t i) u v from fun h => he ⟨i,h⟩) _).symm

theorem Setup.dataMass_keep (h : Setup α β κ L b) (ht : 0 ≤ t) (hn : n < m)
    (J : ℕ) [NeZero J] :
    ENNReal.ofReal (t - strips m J (2-α) b) * ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) ≤
      dataMass n α κ (β*L) t (keep n m J (2-α) (β*L) t b) := by
  have hj : (J:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp_rw [show keep n m J (2-α) (β*L) t b =
      fun u v => ∑ j : Fin J, retention n (2-α) (β*L) b (leftTime t j) (rightTime t j) u v from
    funext fun u => funext fun v => keep_sum ht hn J _ _ _ u v]
  rw [dataMass_sum n α κ (β*L) t (fun _ => by unfold uncurry; fun_prop)]
  have he : ENNReal.ofReal (t - strips m J (2-α) b) =
      ∑ _ : Fin J, ENNReal.ofReal (t / J - m * fromLog (2-α) 1 b) := by
    rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_sub,mul_div_cancel₀ _ hj]
    rfl
  rw [he,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have a := segment ht j
  have hc := (cellIntegral_bounds a.left a.right (measurable_const (a := (1:ℝ≥0∞)))
    (strictDensity_meas n α κ (β*L) b) (fun _ => strictDensity_support)).1
  rw [setLIntegral_const,one_mul,Real.volume_Ioo,strictDensity_total n h.upper h.strength
    h.cap_pos h.margin,← dataMass_retention] at hc
  simp only [mul_one] at hc
  refine le_trans ?_ hc
  rw [← sub_sub,time_width]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (fromLog_pos zero_lt_one _ _).le) _)) _

end NonlinearEW.Positive
