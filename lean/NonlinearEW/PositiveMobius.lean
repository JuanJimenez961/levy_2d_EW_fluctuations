import NonlinearEW.PositiveSubmodular

/-!
# Cancellation for the signed admissibility indicator

If its top Möbius coefficient is nonzero, every proper subset can be
strictly improved by adding vertices. A minimizer of the cost on the
finite powerset therefore has to be the whole set.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive
variable {ι : Type} [DecidableEq ι]

def delta (f : Finset ι → ℝ) (U : Finset ι) :=
  ∑ J ∈ U.powerset, (-1:ℝ) ^ (U.card - J.card) * f J

omit [DecidableEq ι] in
@[simp] theorem delta_empty (f : Finset ι → ℝ) : delta f ∅ = f ∅ := by simp [delta]

theorem delta_insert (f : Finset ι → ℝ) {U : Finset ι} {a : ι} (ha : a ∉ U) :
    delta f (insert a U) = delta (fun J => f (insert a J)) U - delta f U := by
  rw [delta, sum_powerset_insert ha, delta, delta, add_comm, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hs := mem_powerset.mp hJ
  have hc := card_le_card hs
  have ha' : a ∉ J := fun h => ha (hs h)
  rw [card_insert_of_notMem ha, card_insert_of_notMem ha', Nat.succ_sub_succ_eq_sub,
    show U.card+1 - J.card = U.card - J.card + 1 by omega, pow_succ]
  ring

theorem delta_inversion (f : Finset ι → ℝ) (U : Finset ι) :
    ∑ J ∈ U.powerset, delta f J = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [sum_powerset_insert ha, ih]
    have h (J : Finset ι) (hJ : J ∈ U.powerset) :
        delta f (insert a J) = delta (fun I => f (insert a I)) J - delta f J :=
      delta_insert f (fun h => ha (mem_powerset.mp hJ h))
    rw [sum_congr rfl h, sum_sub_distrib, ih, ih, add_sub_cancel]

theorem delta_cancel (f : Finset ι → ℝ) {U : Finset ι} {a : ι} (ha : a ∈ U)
    (h : ∀ J ⊆ U.erase a, f (insert a J) = f J) : delta f U = 0 := by
  have he : delta (fun J => f (insert a J)) (U.erase a) = delta f (U.erase a) := by
    refine sum_congr rfl fun J hJ => ?_
    simp only [h J (mem_powerset.mp hJ)]
  have hs := delta_insert f (notMem_erase a U)
  rw [insert_erase ha, he, sub_self] at hs
  exact hs

omit [DecidableEq ι] in
theorem delta_bound (f : Finset ι → ℝ) (U : Finset ι) (hf : ∀ J ⊆ U, |f J| ≤ 1) :
    |delta f U| ≤ 2 ^ U.card := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _J ∈ U.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro J hJ
      simpa [abs_mul] using hf J (mem_powerset.mp hJ)
    _ = _ := by simp

private theorem sum_supersets (D : Finset ι → ℝ) {U S : Finset ι} (h : U ⊆ S) :
    (∑ A ∈ S.powerset, if U ⊆ A then D A else 0) =
      ∑ V ∈ (S \ U).powerset, D (U ∪ V) := by
  rw [← sum_filter]
  refine sum_bij' (fun A _ => A \ U) (fun V _ => U ∪ V) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    exact mem_powerset.mpr (sdiff_subset_sdiff hA.1 Subset.rfl)
  · intro V hV
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset h ((mem_powerset.mp hV).trans sdiff_subset)), subset_union_left⟩
  · intro A hA
    exact union_sdiff_of_subset (mem_filter.mp hA).2
  · intro V hV
    have hv := mem_powerset.mp hV
    ext i
    have hni : i ∈ V → i ∉ U := fun hi => (mem_sdiff.mp (hv hi)).2
    simp only [mem_sdiff, mem_union]
    tauto
  · intro A hA
    rw [union_sdiff_of_subset (mem_filter.mp hA).2]

/-- Finite difference identity used before integrating the inserted points. -/
theorem delta_duality (f D : Finset ι → ℝ) (S : Finset ι) :
    (∑ A ∈ S.powerset, f A * D A) =
    ∑ U ∈ S.powerset, delta f U * ∑ V ∈ (S \ U).powerset, D (U ∪ V) := by
  calc
    _ = ∑ A ∈ S.powerset, ∑ U ∈ S.powerset, delta f U * (if U ⊆ A then D A else 0) := by
      refine sum_congr rfl fun A hA => ?_
      rw [← delta_inversion f A, sum_mul]
      simp_rw [mul_ite, mul_zero]
      rw [← sum_filter, show S.powerset.filter (fun U => U ⊆ A) = A.powerset by
        ext U; simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (mem_powerset.mp hA), h⟩⟩]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun U hU => ?_
      rw [← mul_sum, sum_supersets D (mem_powerset.mp hU)]

def valid (s : Finset ι → ℝ) (U : Finset ι) := ∀ J ⊆ U, 0 ≤ s J

def flag (s : Finset ι → ℝ) (U : Finset ι) : ℝ :=
  if ∀ J ∈ U.powerset, 0 ≤ s J then 1 else 0

def defect (s : Finset ι → ℝ) (U : Finset ι) := delta (flag s) U

omit [DecidableEq ι] in
theorem flag_one {s : Finset ι → ℝ} {U : Finset ι} (h : valid s U) : flag s U = 1 :=
  ite_eq_left (fun J hJ => h J (mem_powerset.mp hJ))

omit [DecidableEq ι] in
theorem flag_zero {s : Finset ι → ℝ} {U : Finset ι} (h : ¬valid s U) : flag s U = 0 :=
  ite_eq_right (fun h' => h (fun J hJ => h' J (mem_powerset.mpr hJ)))

omit [DecidableEq ι] in
theorem defect_bound (s : Finset ι → ℝ) (U : Finset ι) : |defect s U| ≤ 2 ^ U.card := by
  apply delta_bound
  intro J _
  unfold flag
  split <;> simp

theorem defect_pivotal {s : Finset ι → ℝ} {U : Finset ι} (hd : defect s U ≠ 0)
    {a : ι} (ha : a ∈ U) : ∃ J ⊆ U.erase a, valid s J ∧ ¬valid s (insert a J) := by
  by_contra h
  apply hd
  refine delta_cancel _ ha fun J hJ => ?_
  by_cases hv : valid s J
  · have hv' : valid s (insert a J) := by
      by_contra hv'
      exact h ⟨J,hJ,hv,hv'⟩
    rw [flag_one hv, flag_one hv']
  · have hv' : ¬valid s (insert a J) :=
      fun h' => hv (fun I hI => h' I (hI.trans (subset_insert _ _)))
    rw [flag_zero hv, flag_zero hv']

def Submod (s : Finset ι → ℝ) :=
  ∀ I J, s (I ∪ J) + s (I ∩ J) ≤ s I + s J

theorem improve_cost {s : Finset ι → ℝ} (hs : Submod s)
    {U : Finset ι} (hd : defect s U ≠ 0)
    {B : Finset ι} (hB : B ⊂ U) : ∃ V ⊆ U, s V < s B := by
  obtain ⟨a, ha, hab⟩ := (ssubset_iff_of_subset hB.1).mp hB
  obtain ⟨J,hJ,hv,hv'⟩ := defect_pivotal hd ha
  unfold valid at hv'
  push Not at hv'
  obtain ⟨I,hI,hneg⟩ := hv'
  have hsub : I ∩ B ⊆ J := by
    intro x hx
    obtain ⟨hxI,hxB⟩ := mem_inter.mp hx
    rcases mem_insert.mp (hI hxI) with rfl | h
    · exact False.elim (hab hxB)
    · exact h
  have hIU : I ⊆ U := hI.trans (insert_subset ha (hJ.trans (erase_subset _ _)))
  refine ⟨I ∪ B, union_subset hIU hB.1, ?_⟩
  linarith [hs I B, hv _ hsub]

theorem defect_strict {s : Finset ι → ℝ} (hs : Submod s)
    {U : Finset ι} (hd : defect s U ≠ 0)
    {J : Finset ι} (hJ : J ⊂ U) : s U < s J := by
  obtain ⟨B, hB, hmin⟩ := exists_min_image U.powerset s (powerset_nonempty U)
  have he : B = U := by
    by_contra hne
    have hss : B ⊂ U := (mem_powerset.mp hB).ssubset_of_ne hne
    obtain ⟨V, hV, hlt⟩ := improve_cost hs hd hss
    exact hlt.not_ge (hmin V (mem_powerset.mpr hV))
  obtain ⟨V, hV, hlt⟩ := improve_cost hs hd hJ
  rw [← he]
  exact (hmin V (mem_powerset.mpr hV)).trans_lt hlt

/-- Equation (minbad), including the strict sign on the whole set. -/
theorem minbad {s : Finset ι → ℝ} (hs : Submod s) (he : s ∅ = 0)
    {U : Finset ι} (hU : U.Nonempty) (hd : defect s U ≠ 0) :
    s U < 0 ∧ ∀ J ⊆ U, s U ≤ s J := by
  refine ⟨by simpa [he] using defect_strict hs hd (empty_ssubset.mpr hU), fun J hJ => ?_⟩
  rcases hJ.eq_or_ssubset with rfl | h
  · exact le_rfl
  · exact (defect_strict hs hd h).le

end NonlinearEW.Positive
