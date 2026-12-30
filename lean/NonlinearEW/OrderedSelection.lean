import NonlinearEW.OrderedVisits

/-!
# Subsets of visits and the strict time order
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (subrow bits)
open Finset

def shift (J : Finset ℕ) := J.image Nat.succ

@[simp] lemma shift_nonzero (J : Finset ℕ) : 0 ∉ shift J := by simp [shift]

@[simp] lemma shift_mem (i : ℕ) (J : Finset ℕ) : i+1 ∈ shift J ↔ i ∈ J := by
  simp [shift]

@[simp] lemma shift_card (J : Finset ℕ) : (shift J).card = J.card :=
  card_image_of_injective J Nat.succ_injective

lemma shift_inj : Injective shift := image_injective Nat.succ_injective

lemma split_subset {n : ℕ} {S : Finset ℕ} (h : S ⊆ range (n+1)) :
    ∃ T ⊆ range n, S = shift T ∨ S = insert 0 (shift T) := by
  let T := (range n).filter fun i => i+1 ∈ S
  have he (i : ℕ) : i+1 ∈ shift T ↔ i+1 ∈ S := by
    rw [shift_mem]
    exact ⟨fun h => (mem_filter.mp h).2,fun hi =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp (h hi))),hi⟩⟩
  refine ⟨T,filter_subset _ _,?_⟩
  by_cases h₀ : 0 ∈ S
  · right
    ext i
    cases i with
    | zero => simp [h₀]
    | succ i => simpa [Finset.mem_insert] using (he i).symm
  · left
    ext i
    cases i with
    | zero => simp [h₀]
    | succ i => exact (he i).symm

lemma sum_powerset_shift {M : Type*} [AddCommMonoid M] (T : Finset ℕ) (f : Finset ℕ → M) :
    (∑ J ∈ (shift T).powerset, f J) = ∑ J ∈ T.powerset, f (shift J) := by
  rw [shift,Finset.powerset_image]
  exact Finset.sum_image shift_inj.injOn

lemma subrow_skip {A : Type} [Zero A] (n : ℕ) (p : ℕ → A) (J : Finset ℕ) :
    subrow (n+1) p (bits (shift J)) = subrow n (rest p) (bits J) := by
  have h : rest (bits (shift J)) = bits J := by
    funext i
    simp [rest,bits]
  rw [subrow,ite_eq_right ((NonlinearEW.Positive.bits_true _ _).not.mpr (shift_nonzero _)),h]

lemma subrow_keep {A : Type} [Zero A] (n : ℕ) (p : ℕ → A) (J : Finset ℕ) :
    subrow (n+1) p (bits (insert 0 (shift J))) =
      push (p 0) (subrow n (rest p) (bits J)) := by
  have h : rest (bits (insert 0 (shift J))) = bits J := by
    funext i
    simp [rest,bits]
  rw [subrow,ite_eq_left ((NonlinearEW.Positive.bits_true _ _).mpr (mem_insert_self _ _)),h]

variable {X : Type} [MeasurableSpace X]

lemma additions_shift (p : Path X) (J : Finset ℕ) :
    additions p (shift J) = additions (rest p) J :=
  Finset.sum_image Nat.succ_injective.injOn

instance additions_finite (p : Path X) (J : Finset ℕ) : IsFiniteMeasure (additions p J) := by
  induction J using Finset.induction_on with
  | empty => rw [additions_empty]; infer_instance
  | @insert i J hi ih => rw [additions_insert hi]; infer_instance

variable [MeasurableSingletonClass X] {ρ : ℝ → X → X → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
  {g : ℝ × X → ℝ≥0∞} {s : ℝ}

lemma chain_earlier (m : Env X) (z : Atom X) (hz : z.1 ≤ s) (n : ℕ) (q : ℝ × X) :
    chain ρ w s g (m + Measure.dirac z) n q = chain ρ w s g m n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [chain,lintegral_add_measure,lintegral_dirac,ih]
    have hl : link ρ w s q z = 0 := ite_eq_right fun h => hz.not_gt h.1
    rw [hl,zero_mul,add_zero]

lemma sol_earlier (m : Env X) (p : Path X) {J : Finset ℕ} (hp : ∀ i ∈ J, (p i).1 ≤ s)
    (c : ℝ) (q : ℝ × X) :
    sol ρ w s g c (m + additions p J) q = sol ρ w s g c m q := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [additions_insert hi,add_comm (Measure.dirac (p i)),← add_assoc]
    refine Eq.trans ?_ (ih fun j hj => hp j (mem_insert_of_mem hj))
    unfold sol
    exact congrArg (_ * ·) (tsum_congr fun n =>
      chain_earlier _ (p i) (hp i (mem_insert_self _ _)) n q)

end NonlinearEW.Ordered
