import NonlinearEW.PositiveChargeSum

/-!
# Translating ordered free chains

A common translation changes the time origin. Internal gaps and their
auxiliary-height law are unchanged. Values of a row after the final
atom are immaterial.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator


def shiftClock (α r : ℝ) : Ordered.ClockMap (intensity 2 α) where
  atom := Ordered.clockShift Plane r
  clock := fun s => s-r
  mono := fun _ _ h => sub_lt_sub_right h _
  time := fun z => congrArg Prod.fst (Ordered.clockShift_apply r z)
  invariant := Ordered.clockShift_invariant r

def Translation (n : ℕ) (r : ℝ) (p q : Ordered.Path Plane) : Prop :=
  ∀ i < n+1, q i = ((p i).1 - r,(p i).2)

theorem shiftClock_translation (n : ℕ) (α r : ℝ) (p : Ordered.Path Plane) :
    Translation n r p ((shiftClock α r).row (n+1) p) :=
  fun _ hi => ((shiftClock α r).row_at _ _ hi).trans (Ordered.clockShift_apply r _)

namespace Translation
variable {q : Ordered.Path Plane}

theorem tail (h : Translation (n+1) r p q) : Translation n r (rest p) (rest q) :=
  fun _ hi => h _ (Nat.succ_lt_succ hi)

theorem desc (h : Translation n r p q) (hr : 0 ≤ r) (ht : t ≤ T) :
    descending (n+1) (t-r) (clockRow q) ↔
      descending (n+1) T (clockRow p) ∧ r < (p n).1 ∧ (p 0).1 < t := by
  induction n generalizing t T p q with
  | zero =>
    simp only [descending,clockRow,h 0 (Nat.succ_pos _),Set.mem_Ioo,sub_pos,
      sub_lt_sub_iff_right,and_true]
    exact ⟨fun h => ⟨⟨hr.trans_lt h.1,h.2.trans_le ht⟩,h⟩,fun h => h.2⟩
  | succ n ih =>
    have he := ih h.tail (t:=(p 0).1) (T:=(p 0).1) le_rfl
    have hl : clockRow q 0 = (p 0).1-r := congrArg Prod.fst (h 0 (Nat.succ_pos _))
    rw [descending,hl,Set.mem_Ioo,sub_pos,sub_lt_sub_iff_right]
    change (_ ∧ descending _ _ (clockRow (rest q))) ↔ _
    rw [he,descending]
    constructor
    · rintro ⟨⟨hp,hp'⟩,hd,hn,_⟩
      exact ⟨⟨⟨hr.trans_lt hp,hp'.trans_le ht⟩,hd⟩,hn,hp'⟩
    · rintro ⟨⟨_,hd⟩,hn,ht'⟩
      have hu : (p (n+1)).1 < (p 0).1 := (descending_inside hd n (Nat.lt_succ_self _)).2
      exact ⟨⟨hn.trans hu,ht'⟩,hd,hn,hd.1.2⟩

theorem gap (h : Translation n r p q) (t T : ℝ) (i : ℕ) (hi : i < n) :
    internal n t (clockRow q) i = internal n T (clockRow p) i := by
  rw [internal_eq _ _ hi,internal_eq _ _ hi,innerGap,innerGap,clockRow,clockRow,
    h _ (Nat.lt_succ_of_lt hi),h _ (Nat.succ_lt_succ hi)]
  exact sub_sub_sub_cancel_right ..

theorem chi (h : Translation n r p q) (τ M t T β : ℝ) :
    Positive.chi .free (n+1) τ M t (clockRow q) (sizeRow β q) =
      Positive.chi .free (n+1) τ M T (clockRow p) (sizeRow β p) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (chi_nonneg ..) (chi_nonneg ..)).mp
  rw [free_chi,free_chi]
  refine lintegral_congr fun E => ?_
  refine (free_reads_gap n _ _ (heightRow τ (internal n T (clockRow p)) E) ?_).trans
    (free_reads_size n _ _ _ ?_)
  · intro i hi
    exact congrArg (fun d => height τ d (E i)) (h.gap t T i hi)
  · intro i hi
    simp only [verticalRow,sizeRow,h i hi]

theorem visit (h : Translation n r p q) (β L : ℝ) :
    visitWeight β 0 L (n+1) q = visitWeight β 0 L (n+1) p := by
  unfold visitWeight
  exact prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem inner (h : Translation n r p q) :
    innerHeat n (clockRow q) (placeRow q) = innerHeat n (clockRow p) (placeRow p) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [Chain.innerHeat_succ,Chain.innerHeat_succ,ih h.tail,h 0 (Nat.succ_pos _),
      h.tail 0 (Nat.succ_pos _)]
    simp only [sub_sub_sub_cancel_right]

theorem product (h : Translation n r p q) (β L : ℝ) :
    innerProduct β L n q = innerProduct β L n p := by
  rw [innerProduct,innerProduct,h.inner,h.visit]

end Translation

theorem traceRow_end (g : ℝ × Plane → ℝ≥0∞) (n : ℕ) (p : Ordered.Path Plane) :
    traceRow heat g n ((p 0).1,(p 0).2.1) (rest (clockRow p)) (rest (placeRow p)) =
      g ((p n).1,(p n).2.1) * innerHeat n (clockRow p) (placeRow p) := by
  induction n generalizing p with
  | zero => simp [traceRow,innerHeat]
  | succ n ih =>
    rw [Chain.innerHeat_succ,← mul_assoc,traceRow]
    exact congrArg (· * heat _ _ _) (ih (rest p))

end NonlinearEW.Positive
