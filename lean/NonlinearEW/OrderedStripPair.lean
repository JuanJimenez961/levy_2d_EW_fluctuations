import NonlinearEW.OrderedStripGrid

/-!
# Linear expansion of a block in a mixed moment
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

def PairLower (P : Measure Ω) (W Z Y : Ω → ℝ) (c d : ℝ) (U : Ω → ℝ) : Prop :=
  Integrable (fun ω => W ω * U ω * Z ω * Y ω) P ∧
    c * (d * v P U) ≤ ∫ ω, W ω * U ω * Z ω * Y ω ∂P

section
variable {V W Z Y : Ω → ℝ} {c d : ℝ}

omit [IsProbabilityMeasure P] in
theorem PairLower.sum {ι : Type*} {S : Finset ι} {U : ι → Ω → ℝ}
    (hv : ∀ ω, V ω = ∑ i ∈ S, U i ω) (hv' : v P V = ∑ i ∈ S, v P (U i))
    (hu : ∀ i ∈ S, PairLower P W Z Y c d (U i)) : PairLower P W Z Y c d V := by
  have he (ω : Ω) : W ω * V ω * Z ω * Y ω = ∑ i ∈ S, W ω * U i ω * Z ω * Y ω := by
    rw [hv,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  have hi := fun i hi => (hu i hi).1
  simp only [PairLower,he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,hv',Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (hu i hi).2

omit [IsProbabilityMeasure P] in
theorem PairLower.step (hu : PairLower P W Z Y c d V)
    (h₀ : Integrable (fun ω => W ω * Z ω * Y ω) P)
    (h₁ : c ≤ ∫ ω, W ω * Z ω * Y ω ∂P) :
    c * (1 + d * v P V) ≤ ∫ ω, W ω * (Z ω * (1 + V ω)) * Y ω ∂P := by
  have he (ω : Ω) : W ω * (Z ω * (1 + V ω)) * Y ω =
      W ω * Z ω * Y ω + W ω * V ω * Z ω * Y ω := by ring
  simp_rw [he]
  rw [integral_add h₀ hu.1,mul_add,mul_one]
  exact add_le_add h₁ hu.2

end

namespace Strip
variable (h : Strip α β κ M b) (m C : ℕ) [NeZero C]

theorem product_local (J : ℕ) :
    Determined N P (past (cutAt 1 0 J)) (productOf (h.row hN m C) J) := by
  induction J with
  | zero => simpa using Determined.const (N:=N) (P:=P) (A:=past (cutAt 1 0 0)) 1
  | succ J ih =>
    have hm := cutAt_mono zero_lt_one le_rfl (Nat.le_succ J)
    have ha := ih.mono (past_meas _) (B:=past (cutAt 1 0 (J+1))) (fun _ hz => lt_of_lt_of_le hz hm)
    have hb := (h.row_local hN m C J).mono (slit_meas ..) (B:=past (cutAt 1 0 (J+1)))
      (fun _ hz => hz.2)
    rw [productOf_succ]
    exact ha.mul ((Determined.const 1).add hb)

theorem product_integrable {Y : Ω → ℝ} (hy : MemLp Y 2 P)
    (w : Witness α β (globalCap β M 1) b 1 (cutAt 1 0 J) 0 k F) :
    Integrable (fun ω => (w.sq.variableL2 hN ω * productOf (h.row hN m C) J ω) * Y ω) P := by
  have he := (h.product_local hN m C J).indep (w.sq.determined hN w.late) hN (past_meas _)
    (measurableSet_lt measurable_const measurable_fst)
    (Set.disjoint_left.mpr fun z ha hb => lt_asymm (show z.1 < cutAt 1 0 J from ha) hb)
  have hp := indep_product (h.row_centered hN m C) (h.independent hN m C) J
  exact (independent_square he.symm (Lp.memLp _) hp.1).1.integrable_mul hy

end Strip
end Rate
end NonlinearEW.Ordered
