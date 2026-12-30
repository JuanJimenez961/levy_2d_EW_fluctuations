import NonlinearEW.PositiveReverseCost

/-!
# Splitting a two-endpoint configuration at a smallest gap

Including both endpoints and omitting a smallest height is exactly
equivalent to applying the one-endpoint rule to the two pieces. No
uniqueness of the smallest height is needed.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive

def suffixRow {X : Type} (j : ℕ) (p : ℕ → X) := fun i => p (j+i)

@[fun_prop] theorem measurable_suffixRow {X : Type} [MeasurableSpace X] (j : ℕ) :
    Measurable (suffixRow (X := X) j) :=
  Measurable.of_eval fun i => measurable_pi_apply (j+i)

theorem paste_left {X : Type} {j i : ℕ} (hi : i < j) (p q : ℕ → X) :
    paste j p q i = p i := by
  induction j generalizing p i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi) (rest p)

theorem paste_right {X : Type} (j i : ℕ) (p q : ℕ → X) :
    paste j p q (j+i) = q i := by
  induction j generalizing p with
  | zero => simp [paste]
  | succ j ih =>
    rw [Nat.succ_add,paste]
    exact ih (rest p)

theorem suffix_paste {X : Type} (j : ℕ) (p q : ℕ → X) : suffixRow j (paste j p q) = q := by
  funext i
  exact paste_right _ _ _ _

theorem paste_suffix {X : Type} (j : ℕ) (p : ℕ → X) : paste j p (suffixRow j p) = p := by
  funext i
  rcases lt_or_ge i j with h|h
  · exact paste_left h _ _
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    exact paste_right j i _ _

theorem force_paste (i j : ℕ) (s v : Bits) :
    force (i+j) (paste i s v) = paste i s (force j v) := by
  funext k
  rcases lt_or_ge k i with h|h
  · rw [force,ite_eq_right (by omega),paste_left h,paste_left h]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [force,paste_right,paste_right,force]
    simp

@[simp] theorem fromRight_empty (n : ℕ) (p : Path) : fromRight n p nonePicked = 0 := by
  have he : force n nonePicked = bits {n} := by rw [← bits_empty,force_bits]; simp
  rw [fromRight,he,terminal_cost,sub_self]

theorem bridgePin_split {i j : ℕ} {p r : Path}
    (hp : above i (r 0).1 p) (hr : above j (r 0).1 (rest r)) (s v : Bits) :
    bridgePin (i+j) (paste i p r) (paste i s v) =
      pinned i p s + cost (j+1) r (force j v) - (r 0).1 := by
  have hR : incoming (j+1) r (force j v) = if picked (j+1) (force j v) then (r 0).1 else 0 := by
    have h := incoming_push hr (r 0).2 (force j v)
    have he : push ((r 0).1,(r 0).2) (rest r) = r := by funext k; cases k <;> rfl
    rw [he] at h
    exact h
  have hP : above (i-1) (r 0).1 (rest p) := by
    cases i with
    | zero => trivial
    | succ i => exact hp.2
  rw [bridgePin,force_paste,pinned,pinned,Nat.add_assoc,cost_paste hP hR,incoming_paste hp hR,
    picked_force]
  cases hs : picked i s <;> simp only [Bool.true_and,Bool.false_and,Bool.false_eq_true,
    ↓reduceIte]
  · rw [incoming_empty _ hs]
    ring
  · ring

theorem bridge_score_split {i j : ℕ} {p r : Path}
    (hp : above i (r 0).1 p) (hr : above j (r 0).1 (rest r)) (s v : Bits) :
    score .bridge (i+j) (paste i p r) (selected (i+j) (paste i s v)) =
      pinned i p s + fromRight j r v := by
  have he : paste i nonePicked nonePicked = nonePicked := by
    simpa only [show suffixRow i nonePicked = nonePicked by rfl] using paste_suffix i nonePicked
  rw [score_selected]
  change bridgePin _ _ _ - bridgePin _ _ _ = _
  have h0 := bridgePin_split hp hr nonePicked nonePicked
  rw [he] at h0
  have hcost : cost (j+1) r (force j nonePicked) = (r j).2 :=
    sub_eq_zero.mp (fromRight_empty _ _)
  rw [bridgePin_split hp hr,h0,hcost,fromRight]
  unfold pinned
  rw [cost_none, incoming_empty _ (picked_none _)]
  ring

theorem bridge_valid_split {i j : ℕ} {p r : Path}
    (hp : above i (r 0).1 p) (hr : above j (r 0).1 (rest r)) :
    valid (score .bridge (i+j) (paste i p r)) (range (i+j)) ↔
      (∀ s, 0 ≤ pinned i p s) ∧ (∀ v, 0 ≤ fromRight j r v) := by
  constructor
  · intro h
    have hh (s v : Bits) : 0 ≤ pinned i p s + fromRight j r v := by
      rw [← bridge_score_split hp hr]
      exact h _ (filter_subset _ _)
    refine ⟨fun s => by simpa using hh s nonePicked, fun v => ?_⟩
    simpa only [pinned,cost_none,incoming_empty _ (picked_none _),sub_zero,zero_add] using
      hh nonePicked v
  · rintro ⟨hs,hv⟩ J hJ
    have he := bridge_score_split hp hr (bits J) (suffixRow i (bits J))
    rw [paste_suffix,selected_bits hJ] at he
    rw [he]
    exact add_nonneg (hs _) (hv _)

theorem bridge_valid {n j : ℕ} (hj : j ≤ n) {p : Path}
    (hmin : ∀ i ≤ n, (p j).1 ≤ (p i).1)
    (h : valid (score .bridge n p) (range n)) :
    (∀ s, 0 ≤ pinned j p s) ∧
      (∀ v, 0 ≤ pinned (n-j) (mirror (n-j) (suffixRow j p)) v) := by
  let r := suffixRow j p
  have hp : above j (r 0).1 p := above_iff.mpr (fun i hi => hmin i (by omega))
  have hr : above (n-j) (r 0).1 (rest r) :=
    above_iff.mpr (fun i hi => hmin (j+(i+1)) (by omega))
  have he := bridge_valid_split hp hr
  unfold r at he
  rw [Nat.add_sub_of_le hj,paste_suffix] at he
  exact ⟨(he.mp h).1,right_nonneg (he.mp h).2⟩

end NonlinearEW.Positive
