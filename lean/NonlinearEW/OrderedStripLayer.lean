import NonlinearEW.OrderedStripCell

/-!
# Concatenating strict grid cells with a later ordered witness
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
attribute [local irreducible] blockTerm
variable (h : Strip α β κ M b)

def piece (ha : 0 < a) (hs : Slab 1 l r) (n : ℕ) :=
  Positive.term ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
    (early_control h.pos.le) hs le_rfl n

theorem piece_centered (ha : 0 < a) (hs : Slab 1 l r) (n : ℕ) :
    Centered P (h.piece hN ha hs n) :=
  Positive.term_centered ((zoom h.alpha ha 1).mecke hN) (h.normalized_setup ha)
    (early_control h.pos.le) hs le_rfl n

theorem piece_ae (ha : 0 < a) (hs : Slab 1 l r) (n : ℕ) :
    h.piece hN ha hs n =ᵐ[P] ⇑((h.square ha hs n).variableL2 hN) :=
  ClockMap.variable_at hN (zoom_end h.alpha ha 1)
    ((h.normalized_setup ha).square (early_control h.pos.le) hs le_rfl n)
    (h.square ha hs n)

theorem piece_local (ha : 0 < a) (hs : Slab 1 l r) (n : ℕ) :
    Determined N P (Prod.fst ⁻¹' Ioo (1-a) (entryTime 1 a 0)) (h.piece hN ha hs n) :=
  ((h.square ha hs n).determined hN (h.interval ha hs.left _ n)).congr
    (h.piece_ae hN ha hs n).symm

variable (w : Witness α β (globalCap β M 1) b 1 (entryTime 1 a 0) 0 k F)

include w in
theorem extend (ha : 0 < a) (hat : a ≤ 1) (hs : Slab 1 l r) (n : ℕ) :
    Witness α β (globalCap β M 1) b 1 (1-a) 0 (k+(n+1))
      (concat k F (cell h.alpha ha β M b l r n)) := by
  let G := cell h.alpha ha β M b l r n
  have hT := entryTime_lt ha 1 0
  have hI := h.interval ha hs.left r n
  have hP : Inside (n+1) (past (entryTime 1 a 0)) G := hI.mono fun _ hz => hz.2
  have hL : Inside (n+1) (future (1-a)) G := hI.mono fun _ hz => hz.1
  refine ⟨w.sq.concat ((h.square ha hs n).earlier hP hT.le) w.late hP hT.le,
    fun _ => mul_nonneg (w.nonneg _) (h.nonneg ha hs.left _ _ _),
    (w.weaken (entryTime_ge ha 1 le_rfl)).late.concat hL,?_,?_,
    w.spatial.append w.nonneg (fun _ hp _ hq => ?_)⟩
  · intro p hp
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hp
    exact descending_join (w.ordered _ hf)
      (block_descending h.alpha ha h.beta hat (h.retained hs.left hg))
      hT.le (w.late _ hf) (hP _ hg)
  · intro p hp
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hp
    apply (w.valid _ hf).concat
    rw [globalCap_scale h.beta]
    refine h.accepted hat hs.left hg ?_
    rw [release]
    split
    · exact hT.le
    next hk =>
      have hi : k-1 < k := by omega
      have he : entryTime 1 a 0 < (front k p (k-1)).1 := w.late _ hf _ hi
      simpa only [front,ite_eq_left hi] using he.le
  rw [h.cell_eq hs.left hp hq]
  exact physical_block h.alpha ha h.beta h.cap_pos hat (h.retained hs.left hp) hq

theorem extend_ae (ha : 0 < a) (hat : a ≤ 1) (hs : Slab 1 l r) (n : ℕ) :
    ⇑((h.extend w ha hat hs n).sq.variableL2 hN) =ᵐ[P]
      fun ω => w.sq.variableL2 hN ω * h.piece hN ha hs n ω := by
  have hp := (h.interval ha hs.left r n).mono (B:=past (entryTime 1 a 0))
    (fun _ hz => hz.2)
  exact (w.sq.same_horizon (h.square ha hs n) hN w.late hp (entryTime_lt ha ..).le).trans
    (EventuallyEq.rfl.mul (h.piece_ae hN ha hs n).symm)

theorem extend_second (ha : 0 < a) (hat : a ≤ 1) (hs : Slab 1 l r) (n : ℕ) :
    v P ((h.extend w ha hat hs n).sq.variableL2 hN) =
      v P (w.sq.variableL2 hN) * v P (h.piece hN ha hs n) := by
  have hi := (w.sq.determined hN w.late).indep (h.piece_local hN ha hs n) hN
    (measurableSet_lt measurable_const measurable_fst) (measurable_fst measurableSet_Ioo)
    (Set.disjoint_left.mpr fun z hz hz' => lt_asymm
      (show entryTime 1 a 0 < z.1 from hz) hz'.2)
  refine Eq.trans ?_ (independent_square hi (Lp.memLp _)
    (centered_square (h.piece_centered hN ha hs n))).2
  exact integral_congr_ae ((h.extend_ae hN w ha hat hs n).pow_const 2)

end Strip
end Rate
end NonlinearEW.Ordered
