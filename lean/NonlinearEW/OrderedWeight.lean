import NonlinearEW.OrderedSelection

/-!
# Selection probabilities and their Möbius coefficients

Conditioning on the latest visit replaces χ by its section at that atom.
The difference of the two Möbius coefficients is exactly the coefficient
on the enlarged row. This recurrence combines the two types of latest
visit in the comparison formula.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits delta delta_insert delta_bound)
open Finset

variable {X : Type} [MeasurableSpace X] [Zero X] {χ : ℕ → Path X → ℝ}

structure Mask (χ : ℕ → Path X → ℝ) : Prop where
  meas : ∀ n, Measurable (χ n)
  bound : ∀ n p, |χ n p| ≤ 1

def mobius (χ : ℕ → Path X → ℝ) (k : ℕ) (p : Path X) : ℝ :=
  delta (fun J => χ J.card (subrow k p (bits J))) (range k)

def after (χ : ℕ → Path X → ℝ) (z : Atom X) (k : ℕ) (p : Path X) : ℝ :=
  χ (k+1) (push z p)

omit [Zero X] in
theorem Mask.after (h : Mask χ) (z : Atom X) : Mask (Ordered.after χ z) :=
  ⟨fun k => (h.meas (k+1)).comp (measurable_push measurable_const measurable_id),
    fun k p => h.bound (k+1) (push z p)⟩

theorem Mask.measurable_mobius (h : Mask χ) (k : ℕ) : Measurable (mobius χ k) := by
  unfold mobius delta
  exact Finset.measurable_sum _ fun J _ => measurable_const.mul
    ((h.meas _).comp (NonlinearEW.Positive.measurable_subrow k (bits J) measurable_id))

theorem Mask.mobius_bound (h : Mask χ) (k : ℕ) (p : Path X) : |mobius χ k p| ≤ 2^k := by
  simpa only [mobius,card_range] using delta_bound
    (fun J => χ J.card (subrow k p (bits J))) (range k) (fun _ _ => h.bound _ _)

omit [MeasurableSpace X] in
@[simp] lemma mobius_zero (χ : ℕ → Path X → ℝ) (p : Path X) :
    mobius χ 0 p = χ 0 0 := by simp [mobius,subrow]

omit [MeasurableSpace X] in
lemma mobius_succ (χ : ℕ → Path X → ℝ) (k : ℕ) (z : Atom X) (p : Path X) :
    mobius χ (k+1) (push z p) = mobius (after χ z) k p - mobius χ k p := by
  have hs : range (k+1) = insert 0 (shift (range k)) := split_range k
  rw [mobius,hs,delta_insert _ (shift_nonzero _)]
  have he (f : Finset ℕ → ℝ) : delta f (shift (range k)) =
      delta (fun J => f (shift J)) (range k) := shifted_delta f _
  rw [he,he]
  simp only [card_insert_of_notMem (shift_nonzero _),shift_card,subrow_skip,subrow_keep,
    NonlinearEW.Positive.push_zero,NonlinearEW.Positive.rest_push,mobius,after]

end NonlinearEW.Ordered
