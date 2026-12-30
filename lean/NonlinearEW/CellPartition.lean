import NonlinearEW.CellDeficit

/-!
# Common refinements of overlapping space-time cells

No regularity of the boundary of a cell is required. Compact approximation
and finite Boolean combinations give an exact partition, with null cells
allowed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells

open scoped Classical

structure Partition (η : ℝ≥0∞) where
  n : ℕ
  B : Fin n → Set Base
  meas : ∀ i, MeasurableSet (B i)
  disj : Pairwise (Disjoint on B)
  small : ∀ i, volume (B i) ≤ η

namespace Partition
variable {η : ℝ≥0∞}

def parts (p : Partition η) (D : Set Base) :=
  Finset.univ.filter fun i => p.B i ⊆ D

def Refines (p : Partition η) (D : Set Base) : Prop :=
  D = ⋃ i ∈ p.parts D, p.B i

private lemma cover {A : Set Base} (hm : MeasurableSet A) (hf : volume A ≠ ∞)
    (hp : 0 < η) :
    ∃ s : Finset (Set Base), (∀ D ∈ s, MeasurableSet D ∧ volume D ≤ η) ∧
      A ⊆ ⋃ D ∈ s, D := by
  obtain ⟨K,_,hc,he⟩ := hm.exists_isCompact_sdiff_lt hf hp.ne'
  have h (x : Base) : ∃ U : Set Base, {x} ⊆ U ∧ IsOpen U ∧ volume U < η :=
    Set.exists_isOpen_lt_of_lt {x} _ (by
      rw [show ({x} : Set Base) = ({x.1} : Set ℝ) ×ˢ ({x.2} : Set (Fin 2 → ℝ)) by simp,
        show (volume : Measure Base) = volume.prod volume from rfl, Measure.prod_prod,
        Real.volume_singleton, zero_mul]
      exact hp)
  choose U hU ho hs using h
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hU x (mem_singleton x)⟩)
  refine ⟨insert (A \ K) (t.image U),?_,?_⟩
  · intro D hd
    rcases Finset.mem_insert.mp hd with rfl|h
    · exact ⟨hm.diff hc.measurableSet, he.le⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(ho _).measurableSet,(hs _).le⟩
  intro x hx
  by_cases hK : x ∈ K
  · obtain ⟨u,hu,hex⟩ := mem_iUnion₂.mp (ht hK)
    exact mem_iUnion₂.mpr ⟨U u,Finset.mem_insert_of_mem (Finset.mem_image_of_mem U hu),hex⟩
  exact mem_iUnion₂.mpr ⟨A \ K, Finset.mem_insert_self .., hx,hK⟩

theorem exists_refinement (s : Finset (Set Base))
    (hs : ∀ D ∈ s, MeasurableSet D ∧ volume D ≠ ∞) (hp : 0 < η) :
    ∃ p : Partition η, ∀ D ∈ s, p.Refines D := by
  let A := ⋃ D ∈ s, D
  have hA : MeasurableSet A := s.measurableSet_biUnion fun _ h => (hs _ h).1
  have hF : volume A ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr fun _ h => (hs _ h).2) (measure_biUnion_finset_le s id)
  obtain ⟨c,hc,he⟩ := cover hA hF hp
  let f := s ∪ c
  let code : Base → (↥f → Bool) := fun x i => decide (x ∈ i.val)
  have hm : Measurable code := by
    apply Measurable.of_eval
    intro i
    have hD : MeasurableSet i.val := by
      rcases Finset.mem_union.mp i.property with h|h
      · exact (hs _ h).1
      exact (hc _ h).1
    have ht : Measurable (fun x : Base => if x ∈ i.val then true else false) :=
      Measurable.ite hD measurable_const measurable_const
    convert ht using 1
    ext x
    by_cases hx : x ∈ i.val <;> simp [code,hx]
  let n := Fintype.card (↥f → Bool)
  let e : Fin n ≃ (↥f → Bool) := (Fintype.equivFin _).symm
  let B := fun j : Fin n => A ∩ (code ⁻¹' {e j})
  have hb (j : Fin n) : MeasurableSet (B j) := hA.inter (hm (measurableSet_singleton _))
  have hd : Pairwise (Disjoint on B) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hx hy =>
      h (e.injective ((mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hy.2)))
  have sub (D : Set Base) (hD : D ∈ f) (j : Fin n) (x : Base)
      (hx : x ∈ B j) (hx' : x ∈ D) : B j ⊆ D := by
    intro y hy
    have hxy : code x = code y :=
      (mem_singleton_iff.mp hx.2).trans (mem_singleton_iff.mp hy.2).symm
    have := congrFun hxy ⟨D,hD⟩
    simpa [code,hx'] using this
  have hv (j : Fin n) : volume (B j) ≤ η := by
    rcases (B j).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    obtain ⟨D,hD,hx'⟩ := mem_iUnion₂.mp (he hx.1)
    exact (measure_mono (sub D (Finset.mem_union_right _ hD) _ _ hx hx')).trans (hc D hD).2
  let p : Partition η := ⟨n,B,hb,hd,hv⟩
  refine ⟨p, fun D hD => Subset.antisymm ?_ ?_⟩
  · intro x hx
    let j := e.symm (code x)
    have hj : x ∈ B j := ⟨mem_iUnion₂.mpr ⟨D,hD,hx⟩, by simp [j]⟩
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      sub D (Finset.mem_union_left _ hD) j x hj hx⟩, hj⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hj).2 h

end Partition
end NonlinearEW.Cells
