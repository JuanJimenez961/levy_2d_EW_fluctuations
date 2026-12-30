import NonlinearEW.OrderedStripLayer

/-!
# A strict block split into fine time cells
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive (Plane Row retained Strict StrictAt innerGap strictKernel strictKernel_eq
  strict_support withinCell clockRow sizeRow area area_nn sliceSquare Slab Control Setup
  ell smallScale vertical leftTime rightTime segment)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat
variable {α β κ τ M L a b l r s : ℝ}
    {n k i j m J : ℕ} {p u : Path Plane} {F : Path Plane → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α))
namespace Strip
attribute [local irreducible] cell blockTerm
variable (h : Strip α β κ M b)
variable {C : ℕ} [NeZero C]

def pack (ha : 0 < a) (m : ℕ) (i : Fin C) :=
  Positive.block ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
    (early_control h.pos.le) (segment zero_le_one i) le_rfl m

def group (ha : 0 < a) (m C : ℕ) [NeZero C] (ω : Ω) :=
  ∑ i : Fin C, h.pack hN ha m i ω

lemma pack_sum (ha : 0 < a) (m : ℕ) (i : Fin C) (ω : Ω) :
    h.pack hN ha m i ω =
      ∑ n ∈ Finset.range m, h.piece hN ha (segment zero_le_one i) n ω := rfl

lemma pack_v (ha : 0 < a) (m : ℕ) (i : Fin C) :
    v P (h.pack hN ha m i) =
      ∑ n ∈ Finset.range m, v P (h.piece hN ha (segment zero_le_one i) n) :=
  Positive.block_v ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
    (early_control h.pos.le) (segment zero_le_one i) le_rfl m

lemma pack_centered (ha : 0 < a) (m : ℕ) (i : Fin C) :
    Centered P (h.pack hN ha m i) :=
  Positive.block_centered ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
    (early_control h.pos.le) (segment zero_le_one i) le_rfl m

lemma pack_independent (ha : 0 < a) (m C : ℕ) [NeZero C] :
    iIndepFun (h.pack hN ha m (C:=C)) P := by
  let A (i : Fin C) : Set (Atom Plane) := Prod.fst ⁻¹' Ioo (leftTime 1 i) (rightTime 1 i)
  let H := (zoom h.alpha ha 1).mecke hN
  refine determined_independent (U:=A) H (fun _ => measurable_fst measurableSet_Ioo) ?_
    (fun i => Positive.block_local H (h.normalized_setup ha) (early_control h.pos.le)
      (segment zero_le_one i) le_rfl m)
  exact fun _ _ hij => Set.disjoint_left.mpr fun _ hu hv =>
    Set.disjoint_left.mp (Positive.segments_disjoint zero_le_one C hij) hu hv

theorem group_centered (ha : 0 < a) (m C : ℕ) [NeZero C] :
    Centered P (h.group hN ha m C) :=
  Centered.sum Finset.univ fun i _ => h.pack_centered hN ha m i

lemma group_sum (ha : 0 < a) (m C : ℕ) [NeZero C] (ω : Ω) :
    h.group hN ha m C ω = ∑ i : Fin C, h.pack hN ha m i ω := rfl

theorem group_v (ha : 0 < a) (m C : ℕ) [NeZero C] :
    v P (h.group hN ha m C) = ∑ i : Fin C, v P (h.pack hN ha m i) :=
  (Centered.sums_indep (h.pack_centered hN ha m) (h.pack_independent hN ha m C)
    Finset.univ).1

theorem group_local (ha : 0 < a) (m C : ℕ) [NeZero C] :
    Determined N P (Prod.fst ⁻¹' Ioo (1-a) (entryTime 1 a 0)) (h.group hN ha m C) :=
  Determined.sum fun i _ => Determined.sum (S:=Finset.range m) fun n _ =>
    h.piece_local hN ha (segment zero_le_one i) n

theorem group_scaled (ha : 0 < a) (m C : ℕ) [NeZero C] :
    h.group hN ha m C =
      fun ω => √(localLambda α κ a * (2-α)) *
        Positive.restricted ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
          (early_control h.pos.le) zero_le_one m C ω := by
  have hp := Real.sqrt_pos_of_pos (mul_pos (localLambda_pos α h.strength ha) h.pos)
  funext ω
  rw [group,Positive.restricted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Positive.part,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

def row (m C : ℕ) [NeZero C] (j : ℕ) :=
  h.group hN (scaleAt_pos zero_lt_one 0 j) m C

theorem row_centered (m C : ℕ) [NeZero C] (j : ℕ) :
    Centered P (h.row hN m C j) := h.group_centered hN _ _ _

theorem row_local (m C : ℕ) [NeZero C] (j : ℕ) :
    Determined N P (slit 1 0 j) (h.row hN m C j) := by
  rw [slit,cutAt_step]
  exact h.group_local hN _ _ _

theorem independent (m C : ℕ) [NeZero C] : iIndepFun (h.row hN m C) P :=
  determined_independent hN (slit_meas 1 0) (slit_disjoint zero_lt_one le_rfl)
    (h.row_local hN m C)

end Strip
end Rate
end NonlinearEW.Ordered
