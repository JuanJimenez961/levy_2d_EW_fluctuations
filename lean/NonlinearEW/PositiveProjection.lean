import NonlinearEW.PositiveCutoff

/-!
# Projecting all inequalities onto a subset

`compress` merges incoming heights by minimum and removes the
unselected vertices. The alignment relation transports further
selections in both directions, also for the two endpoint convention.
-/
open Finset
noncomputable section
namespace NonlinearEW.Positive

def compress : ℕ → Path → Bits → Path
  | 0, p, _ => p
  | n+1, p, s => if s 0 then push (p 0) (compress n (rest p) (rest s))
      else compress n (mergePath p) (rest s)

/-- The original and compressed selections choose the same vertices. -/
def aligned : ℕ → Bits → Bits → Bits → Prop
  | 0, _, _, _ => True
  | n+1, s, v, w => if s 0 then v 0 = w 0 ∧ aligned n (rest s) (rest v) (rest w)
      else v 0 = false ∧ aligned n (rest s) (rest v) w

theorem aligned_empty (n : ℕ) (s : Bits) : aligned n s nonePicked nonePicked := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [aligned]
    split <;> exact ⟨rfl,ih _⟩

theorem aligned_subset {n : ℕ} {s v w : Bits} (h : aligned n s v w) :
    selected n v ⊆ selected n s := by
  suffices h' : ∀ i < n, v i = true → s i = true from fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,h' i (mem_range.mp (mem_filter.mp hi).1)
      (mem_filter.mp hi).2⟩
  induction n generalizing s v w with
  | zero => simp
  | succ n ih =>
    rw [aligned] at h
    intro i hi
    cases i with
    | zero =>
      split at h
      · exact fun _ => by assumption
      · simp [h.1]
    | succ i =>
      split at h <;> exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem aligned_lift (n : ℕ) (s w : Bits) : ∃ v, aligned n s v w := by
  induction n generalizing s w with
  | zero => exact ⟨nonePicked,trivial⟩
  | succ n ih =>
    cases hs : s 0 with
    | false =>
      obtain ⟨v,hv⟩ := ih (rest s) w
      exact ⟨push false v,by rw [aligned,ite_eq_right (by simp [hs])]; exact ⟨rfl,hv⟩⟩
    | true =>
      obtain ⟨v,hv⟩ := ih (rest s) (rest w)
      exact ⟨push (w 0) v,by rw [aligned,ite_eq_left hs]; exact ⟨rfl,hv⟩⟩

theorem aligned_drop {n : ℕ} {s v : Bits} (h : ∀ i < n, v i = true → s i = true) :
    ∃ w, aligned n s v w := by
  induction n generalizing s v with
  | zero => exact ⟨nonePicked,trivial⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih (s := rest s) (v := rest v)
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    by_cases hs : s 0
    · exact ⟨push (v 0) w,by rw [aligned,ite_eq_left hs]; exact ⟨rfl,hw⟩⟩
    · have hv : v 0 = false := Bool.eq_false_iff.mpr (fun e => hs (h _ (Nat.succ_pos _) e))
      exact ⟨w,by rw [aligned,ite_eq_right hs]; exact ⟨hv,hw⟩⟩

theorem picked_force (n : ℕ) (v : Bits) : picked (n+1) (force n v) = true := by
  induction n generalizing v with
  | zero => simp [force,picked]
  | succ n ih => rw [force_succ,picked,rest_push,ih]; simp

theorem aligned_cost {n : ℕ} {s v w : Bits} (h : aligned n s v w) (p : Path) :
    picked n v = picked (selected n s).card w ∧
    incoming n p v = incoming (selected n s).card (compress n p s) w ∧
    cost n p v = cost (selected n s).card (compress n p s) w ∧
    incoming (n+1) p (force n v) =
      incoming ((selected n s).card+1) (compress n p s) (force (selected n s).card w) ∧
    cost (n+1) p (force n v) =
      cost ((selected n s).card+1) (compress n p s) (force (selected n s).card w) := by
  induction n generalizing s v w p with
  | zero => simp [selected,compress,picked,incoming,cost,force]
  | succ n ih =>
    rw [aligned] at h
    rw [card_selected_succ,compress]
    split
    next hs =>
      rw [ite_eq_left hs] at h
      obtain ⟨hp,hi,hc,hi',hc'⟩ := ih h.2 (rest p)
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp only [picked,h.1,hp]
      · simp only [incoming,push_zero,rest_push,h.1,hp,hi]
      · simp only [cost,push_zero,rest_push,h.1,hi,hc]
      · rw [force_succ,force_succ _ w]
        conv_lhs => rw [incoming,push_zero,rest_push,h.1,hi',picked_force]
        conv_rhs => rw [incoming,push_zero,rest_push,push_zero,rest_push,picked_force]
      · rw [force_succ,force_succ _ w]
        conv_lhs => rw [cost,push_zero,rest_push,h.1,hi',hc']
        conv_rhs => rw [cost,push_zero,rest_push,push_zero,rest_push]
    next hs =>
      rw [ite_eq_right hs] at h
      obtain ⟨hp,hi,hc,hi',hc'⟩ := ih h.2 (mergePath p)
      rw [Nat.add_zero,force_succ,h.1,incoming_remove,cost_remove,hi',hc']
      have ee : v = push false (rest v) := by
        funext i
        cases i with
        | zero => exact h.1
        | succ i => rfl
      have he : picked (n+1) v = picked n (rest v) := by simp [picked,h.1]
      refine ⟨he.trans hp,?_,?_,rfl,rfl⟩
      · cases n with
        | zero => simp [selected,incoming,picked,h.1]
        | succ n => exact (congrArg (incoming _ p) ee).trans ((incoming_remove _ _ _).trans hi)
      · cases n with
        | zero => simp [selected,cost,h.1]
        | succ n => exact (congrArg (cost _ p) ee).trans ((cost_remove _ _ _).trans hc)


theorem bits_selected (n : ℕ) (s : Bits) (i : ℕ) (hi : i < n) :
    bits (selected n s) i = s i := by simp [bits,selected,hi]

theorem bits_forced_selected (n : ℕ) (s : Bits) (i : ℕ) (hi : i < n+1) :
    bits (insert n (selected n s)) i = force n s i := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
  · simp [bits,selected,h,h.ne,force]
  · simp [force]

theorem score_selected (e : Ends) (n : ℕ) (s : Bits) (p : Path) :
    score e n p (selected n s) =
      match e with
      | .free => cost n p s
      | .point => pinned n p s
      | .bridge => bridgePin n p s - bridgePin n p nonePicked := by
  obtain ⟨_,hi,hc⟩ := prefix_congr _ (bits_selected n s) p
  obtain ⟨_,hi',hc'⟩ := prefix_congr _ (bits_forced_selected n s) p
  cases e with
  | free => exact hc
  | point => exact congrArg₂ (· - ·) hc hi
  | bridge =>
    have he : force n nonePicked = bits {n} := by rw [← bits_empty,force_bits]; simp
    simp only [score,bridgePin,pinned,he,hi',hc']

theorem aligned_bridge {n : ℕ} {s v w : Bits} (h : aligned n s v w) (p : Path) :
    bridgePin n p v = bridgePin (selected n s).card (compress n p s) w := by
  obtain ⟨_,_,_,hi,hc⟩ := aligned_cost h p
  exact congrArg₂ (· - ·) hc hi

theorem aligned_score {n : ℕ} {s v w : Bits} (h : aligned n s v w) (p : Path) (e : Ends) :
    score e n p (selected n v) =
      score e (selected n s).card (compress n p s) (selected (selected n s).card w) := by
  obtain ⟨_,hi,hc,_⟩ := aligned_cost h p
  rw [score_selected,score_selected]
  cases e with
  | free => exact hc
  | point => exact congrArg₂ (· - ·) hc hi
  | bridge => exact congrArg₂ (· - ·) (aligned_bridge h p) (aligned_bridge (aligned_empty _ _) p)

theorem valid_compress (n : ℕ) (s : Bits) (p : Path) (e : Ends) :
    valid (score e n p) (selected n s) ↔
      valid (score e (selected n s).card (compress n p s)) (range (selected n s).card) := by
  constructor
  · intro h J hJ
    obtain ⟨v,hv⟩ := aligned_lift n s (bits J)
    have he := aligned_score hv p e
    rw [selected_bits hJ] at he
    exact he ▸ h _ (aligned_subset hv)
  · intro h J hJ
    have hj : J ⊆ range n := hJ.trans (filter_subset _ _)
    obtain ⟨w,hw⟩ := aligned_drop (n := n) (s := s) (v := bits J)
      (fun i _ hi => (mem_filter.mp (hJ ((bits_true _ _).mp hi))).2)
    have he := aligned_score hw p e
    rw [selected_bits hj] at he
    exact he.symm ▸ h _ (filter_subset _ _)

theorem flag_compress (n : ℕ) (s : Bits) (p : Path) (e : Ends) :
    flag (score e n p) (selected n s) =
      flag (score e (selected n s).card (compress n p s)) (range (selected n s).card) := by
  by_cases h : valid (score e n p) (selected n s)
  · rw [flag_one h,flag_one ((valid_compress _ _ _ _).mp h)]
  · rw [flag_zero h,flag_zero (mt (valid_compress _ _ _ _).mpr h)]

@[fun_prop] theorem measurable_mergePath : Measurable mergePath := by
  unfold mergePath
  fun_prop

@[fun_prop] theorem measurable_compress (n : ℕ) (s : Bits) :
    Measurable fun p => compress n p s := by
  induction n generalizing s with
  | zero => exact measurable_id
  | succ n ih =>
    by_cases h : s 0
    · simp only [compress,ite_eq_left h]
      exact measurable_push (measurable_pi_apply 0) ((ih _).comp measurable_row_rest)
    · simp only [compress,ite_eq_right h]
      exact (ih _).comp measurable_mergePath

end NonlinearEW.Positive
