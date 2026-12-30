import NonlinearEW.PositiveMarginal

/-!
# Integrating the chains between fixed vertices

Each connected component contains one fixed vertex. In a gap between
fixed vertices the recursions sum over all possible single cuts. The
loose recursion starts without an incoming edge. The tied recursion
starts with an incoming edge from an additional fixed vertex.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Chain
variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure X} [SFinite μ]
    {A : X → ℝ≥0∞} {E : X → X → ℝ≥0∞} {C : ℝ≥0∞}

def entry (E : X → X → ℝ≥0∞) (n : ℕ) (z : X) (p : ℕ → X) :=
  if n = 0 then 1 else E z (p 0)

mutual
  def loose (A : X → ℝ≥0∞) (E : X → X → ℝ≥0∞) : ℕ → Bits → (ℕ → X) → ℝ≥0∞
    | 0, _, _ => 1
    | n+1, s, p =>
      if s 0 then tied A E n (rest s) (p 0) (rest p)
      else A (p 0) * entry E n (p 0) (rest p) * loose A E n (rest s) (rest p)
  def tied (A : X → ℝ≥0∞) (E : X → X → ℝ≥0∞) : ℕ → Bits → X → (ℕ → X) → ℝ≥0∞
    | 0, _, _, _ => 1
    | n+1, s, z, p =>
      if s 0 then tied A E n (rest s) (p 0) (rest p)
      else A (p 0) * E z (p 0) * tied A E n (rest s) (p 0) (rest p) +
        (if picked n (rest s) then
          A (p 0) * entry E n (p 0) (rest p) * loose A E n (rest s) (rest p) else 0)
end

omit [Zero X] in
theorem tree_meas (hA : Measurable A) (hE : Measurable (uncurry E)) (n : ℕ) (s : Bits) :
    Measurable (loose A E n s) ∧ Measurable (uncurry (tied A E n s)) := by
  induction n generalizing s with
  | zero => exact ⟨measurable_const,measurable_const⟩
  | succ n ih =>
    have hf : Measurable fun p : ℕ → X => tied A E n (rest s) (p 0) (rest p) :=
      (ih (rest s)).2.comp ((measurable_pi_apply 0).prodMk measurable_row_rest)
    have hi : Measurable fun p : ℕ → X => entry E n (p 0) (rest p) :=
      Measurable.ite (by simp) measurable_const
        (show Measurable fun p : ℕ → X => E (p 0) (p 1) from
          hE.comp (show Measurable fun p : ℕ → X => (p 0,p 1) by fun_prop))
    have hg : Measurable fun p : ℕ → X =>
        A (p 0) * entry E n (p 0) (rest p) * loose A E n (rest s) (rest p) :=
      ((hA.comp (measurable_pi_apply 0)).mul hi).mul ((ih (rest s)).1.comp measurable_row_rest)
    constructor
    · simp only [show loose A E (n+1) s = fun p =>
          if s 0 then tied A E n (rest s) (p 0) (rest p)
          else A (p 0) * entry E n (p 0) (rest p) * loose A E n (rest s) (rest p)
          by funext; rw [loose]]
      exact Measurable.ite (by simp) hf hg
    · unfold uncurry
      simp only [tied]
      exact Measurable.ite (by simp) (hf.comp measurable_snd)
        ((((hA.comp ((measurable_pi_apply 0).comp measurable_snd)).mul
          (hE.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))).mul
          (hf.comp measurable_snd)).add (Measurable.ite (by simp)
            (hg.comp measurable_snd) measurable_const))

structure EdgeBound (μ : Measure X) (A : X → ℝ≥0∞) (E : X → X → ℝ≥0∞) (C : ℝ≥0∞) : Prop where
  vertex : Measurable A
  edge : Measurable (uncurry E)
  next : ∀ z, (∫⁻ q, A q * E z q ∂μ) ≤ C
  prev : ∀ z, (∫⁻ q, A q * E q z ∂μ) ≤ C

namespace EdgeBound
omit [SFinite μ] [Zero X] in
theorem loose_meas (h : EdgeBound μ A E C) (k : ℕ) (s : Bits) : Measurable (loose A E k s) :=
  (tree_meas h.vertex h.edge _ _).1

omit [SFinite μ] [Zero X] in
theorem tied_meas (h : EdgeBound μ A E C) (k : ℕ) (s : Bits) (z : X) :
    Measurable (tied A E k s z) :=
  (tree_meas h.vertex h.edge _ _).2.comp (measurable_const.prodMk measurable_id)


theorem loose_free (h : EdgeBound μ A E C) {k : ℕ} {s : Bits} (p : ℕ → X)
    (hs : s 0 = false) (ht : picked k (rest s)) :
    (∫⁻ q, loose A E (k+1) s q ∂partialLaw μ (k+1) s p) ≤
      C * ∫⁻ q, loose A E k (rest s) q ∂partialLaw μ k (rest s) (rest p) := by
  have hk : k ≠ 0 := by rintro rfl; simp [picked] at ht
  have hm := h.loose_meas (k+1) s
  rw [partialLaw_step k s p hm]
  have he : hold μ (s 0) (p 0) = μ := by simp [hold,hs]
  have hms : Measurable (uncurry (fun z q => loose A E (k+1) s (push z q))) :=
    hm.comp (measurable_row_push measurable_fst measurable_snd)
  rw [he, lintegral_lintegral_swap hms.aemeasurable,
    ← lintegral_const_mul _ (h.loose_meas k _)]
  refine lintegral_mono fun q => ?_
  simp only [loose,hs,Bool.false_eq_true,↓reduceIte,push_zero,rest_push,entry,hk]
  have hn : Measurable fun z => A z * E z (q 0) :=
    h.vertex.mul (h.edge.comp (measurable_id.prodMk measurable_const))
  rw [lintegral_mul_const _ hn]
  exact mul_le_mul_left (h.prev _) _

theorem tied_free (h : EdgeBound μ A E C) {k : ℕ} {s : Bits} (p : ℕ → X) (z : X)
    (hs : s 0 = false) {D : ℝ≥0∞}
    (ht : ∀ u, (∫⁻ q, tied A E k (rest s) u q ∂partialLaw μ k (rest s) (rest p)) ≤ D) :
    (∫⁻ q, tied A E (k+1) s z q ∂partialLaw μ (k+1) s p) ≤
      C * D + if picked k (rest s) then
        (∫⁻ q, loose A E (k+1) s q ∂partialLaw μ (k+1) s p) else 0 := by
  let J (q : ℕ → X) := A (q 0) * E z (q 0) * tied A E k (rest s) (q 0) (rest q)
  have hn : Measurable fun u => A u * E z u :=
    h.vertex.mul (h.edge.comp (measurable_const.prodMk measurable_id))
  have hm : Measurable J := (hn.comp (measurable_pi_apply 0)).mul
    ((tree_meas h.vertex h.edge k (rest s)).2.comp
      ((measurable_pi_apply 0).prodMk measurable_row_rest))
  have hJ : (∫⁻ q, J q ∂partialLaw μ (k+1) s p) ≤ C * D := by
    rw [partialLaw_step k s p hm, show hold μ (s 0) (p 0) = μ by simp [hold,hs]]
    refine le_trans ?_ (mul_le_mul_left (h.next z) D)
    rw [← lintegral_mul_const _ hn]
    refine lintegral_mono fun u => ?_
    simp only [J,push_zero,rest_push]
    rw [lintegral_const_mul _ (h.tied_meas k (rest s) u)]
    exact mul_le_mul_right (ht u) _
  have he : tied A E (k+1) s z =
      fun q => J q + if picked k (rest s) then loose A E (k+1) s q else 0 := by
    funext q
    simp [tied,J,loose,hs]
  rw [he,lintegral_add_left hm]
  refine add_le_add hJ ?_
  cases picked k (rest s) <;> simp

theorem tree_bound (h : EdgeBound μ A E C) (k : ℕ) (s : Bits) (p : ℕ → X) :
    (picked k s → (∫⁻ q, loose A E k s q ∂partialLaw μ k s p) ≤ (1+2*C)^k) ∧
      ∀ z, (∫⁻ q, tied A E k s z q ∂partialLaw μ k s p) ≤ (1+2*C)^k := by
  induction k generalizing s p with
  | zero => simp [partialLaw,tied,loose]
  | succ k ih =>
    have ht := ih (rest s) (rest p)
    have hm : (1+2*C)^k ≤ (1+2*C)^(k+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right' le_self_add
    cases hs : s 0 with
    | true =>
      have he : hold μ (s 0) (p 0) = Measure.dirac (p 0) := by simp [hold,hs]
      constructor
      · intro _
        rw [partialLaw_step _ _ _ (h.loose_meas _ _),he,lintegral_dirac' _ (by
          apply Measurable.lintegral_prod_right
          exact (h.loose_meas _ _).comp (measurable_row_push measurable_fst measurable_snd))]
        simp only [loose,hs,push_zero,rest_push,↓reduceIte]
        exact (ht.2 _).trans hm
      · intro z
        rw [partialLaw_step _ _ _ (h.tied_meas _ _ _),he,lintegral_dirac' _ (by
          apply Measurable.lintegral_prod_right
          exact (h.tied_meas _ _ _).comp (measurable_row_push measurable_fst measurable_snd))]
        simp only [tied,hs,push_zero,rest_push,↓reduceIte]
        exact (ht.2 _).trans hm
    | false =>
      have hw (hp : picked k (rest s)) :
          (∫⁻ q, loose A E (k+1) s q ∂partialLaw μ (k+1) s p) ≤ C * (1+2*C)^k :=
        (h.loose_free p hs hp).trans (mul_le_mul_right (ht.1 hp) C)
      have hd : C * (1+2*C)^k + C * (1+2*C)^k ≤ (1+2*C)^(k+1) := by
        rw [← two_mul,← mul_assoc,pow_succ',add_mul]
        exact le_add_self
      constructor
      · intro hp
        simp only [picked,hs,Bool.false_or] at hp
        exact (hw hp).trans (le_self_add.trans hd)
      · intro z
        refine (h.tied_free p z hs ht.2).trans (le_trans (add_le_add le_rfl ?_) hd)
        split
        · exact hw ‹_›
        · exact bot_le

end EdgeBound
end Chain
end NonlinearEW.Positive
