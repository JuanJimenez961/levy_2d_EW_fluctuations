import NonlinearEW.CellPolynomial

/-!
# Step kernels on ordered pairs of space-time points
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open scoped Classical

structure Patch where
  A : Set Base
  B : Set Base
  c : ℝ≥0∞
  ma : MeasurableSet A
  mb : MeasurableSet B
  fa : volume A ≠ ∞
  fb : volume B ≠ ∞
  fc : c ≠ ∞

def rectangle (A B : Set Base) (c : ℝ≥0∞) (q p : Base) :=
  if q ∈ A ∧ p ∈ B then c else 0

def Patch.value (z : Patch) := rectangle z.A z.B z.c

inductive StepKernel : (Base → Base → ℝ≥0∞) → Prop where
  | zero : StepKernel (fun _ _ => 0)
  | rect (A B : Set Base) (c : ℝ≥0∞) (ha : MeasurableSet A) (hb : MeasurableSet B)
      (hf : volume B ≠ ∞) (hc : c ≠ ∞) : StepKernel (rectangle A B c)
  | plus {f g : Base → Base → ℝ≥0∞} (hf : StepKernel f) (hg : StepKernel g) :
      StepKernel (fun q p => f q p + g q p)

namespace StepKernel
variable {f : Base → Base → ℝ≥0∞}

lemma meas (h : StepKernel f) : Measurable (uncurry f) := by
  induction h with
  | zero => exact measurable_const
  | rect A B c ha hb _ _ => exact Measurable.ite (ha.prod hb) measurable_const measurable_const
  | plus _ _ h1 h2 => exact h1.add h2

lemma sum {ι : Type*} (s : Finset ι) {g : ι → Base → Base → ℝ≥0∞}
    (hg : ∀ i ∈ s, StepKernel (g i)) : StepKernel (fun q p => ∑ i ∈ s, g i q p) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self ..)).plus (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

lemma on_partition {p : Partition 1} {c : Fin p.n → Fin p.n → ℝ≥0∞}
    (hc : ∀ i j, c i j ≠ ∞)
    (he : ∀ i j, ∀ x ∈ p.B i, ∀ y ∈ p.B j, f x y = c i j)
    (hs : ∀ x y, f x y ≠ 0 → (∃ i, x ∈ p.B i) ∧ ∃ j, y ∈ p.B j) :
    StepKernel f := by
  have hh : f = fun x y => ∑ i, ∑ j, rectangle (p.B i) (p.B j) (c i j) x y := by
    ext x y
    by_cases hx : ∃ i, x ∈ p.B i
    · obtain ⟨i,hi⟩ := hx
      rw [Finset.sum_eq_single i]
      · by_cases hy : ∃ j, y ∈ p.B j
        · obtain ⟨j,hj⟩ := hy
          rw [Finset.sum_eq_single j]
          · rw [he _ _ x hi y hj,rectangle,ite_eq_left ⟨hi,hj⟩]
          · intro k _ hk
            have hn : y ∉ p.B k := fun h => Set.disjoint_left.mp (p.disj hk) h hj
            simp [rectangle,hn]
          · simp
        · have hz : f x y = 0 := by_contra fun h => hy (hs x y h).2
          push Not at hy
          simp [hz,rectangle,hy]
      · intro k _ hk
        have hn : x ∉ p.B k := fun h => Set.disjoint_left.mp (p.disj hk) h hi
        simp [rectangle,hn]
      · simp
    · have hz : f x y = 0 := by_contra fun h => hx (hs x y h).1
      push Not at hx
      simp [hz,rectangle,hx]
  rw [hh]
  apply sum
  intro i _
  apply sum
  intro j _
  exact rect _ _ _ (p.meas i) (p.meas j) (ne_top_of_le_ne_top ENNReal.one_ne_top (p.small j)) (hc i j)

end StepKernel

lemma Partition.Refines.contains {η : ℝ≥0∞} {p : Partition η} {D : Set Base}
    (h : p.Refines D) {x : Base} (hx : x ∈ D) : ∃ i, x ∈ p.B i ∧ p.B i ⊆ D := by
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (h ▸ hx : x ∈ ⋃ i ∈ p.parts D, p.B i)
  exact ⟨i,he,(Finset.mem_filter.mp hi).2⟩

lemma Partition.Refines.uniform {η : ℝ≥0∞} {p : Partition η} {D : Set Base}
    (h : p.Refines D) {x : Base} {i : Fin p.n} (hx : x ∈ p.B i) :
    x ∈ D ↔ p.B i ⊆ D := by
  refine ⟨fun h' => ?_,fun h' => h' hx⟩
  obtain ⟨j,hj,he⟩ := h.contains h'
  have e : i = j := by_contra fun h => Set.disjoint_left.mp (p.disj h) hx hj
  exact e.symm ▸ he

def upper (s : Finset Patch) (x y : Base) : ℝ≥0∞ := s.sup fun z => z.value x y

theorem upper_step (s : Finset Patch) : StepKernel (upper s) := by
  let sets := s.image Patch.A ∪ s.image Patch.B
  have hm (D : Set Base) (h : D ∈ sets) : MeasurableSet D ∧ volume D ≠ ∞ := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨z.ma,z.fa⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨z.mb,z.fb⟩
  obtain ⟨p,hp⟩ := Partition.exists_refinement sets hm zero_lt_one
  have A (z : Patch) (hz : z ∈ s) := hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Patch.A hz))
  have B (z : Patch) (hz : z ∈ s) := hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Patch.B hz))
  let c := fun i j => s.sup fun z => if p.B i ⊆ z.A ∧ p.B j ⊆ z.B then z.c else 0
  apply StepKernel.on_partition (p := p) (c := c)
  · intro i j
    apply ne_of_lt
    exact (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun z _ => by
      split
      · exact lt_top_iff_ne_top.mpr z.fc
      · exact ENNReal.zero_lt_top
  · intro i j x hx y hy
    refine Finset.sup_congr rfl ?_
    intro z hz
    simp only [Patch.value,rectangle,(A _ hz).uniform hx,(B _ hz).uniform hy]
  · intro x y h
    have hh : ∃ z ∈ s, x ∈ z.A ∧ y ∈ z.B := by
      by_contra hn
      push Not at hn
      apply h
      refine le_antisymm (Finset.sup_le fun z hz => ?_) bot_le
      rw [Patch.value,rectangle,ite_eq_right (fun h => hn z hz h.1 h.2)]
    obtain ⟨z,hz,hx,hy⟩ := hh
    obtain ⟨i,hi,_⟩ := (A _ hz).contains hx
    obtain ⟨j,hj,_⟩ := (B _ hz).contains hy
    exact ⟨⟨i,hi⟩,j,hj⟩

end NonlinearEW.Cells
