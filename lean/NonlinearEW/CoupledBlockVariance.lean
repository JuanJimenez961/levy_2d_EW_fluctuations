import NonlinearEW.PositiveNormalRate

/-!
# Exact variance of the restricted field with a first-order perturbation

On each time cell the perturbation changes only the first homogeneous chaos.
Its diagonal contribution is the energy of the combined endpoint minus
that of the original endpoint, with the same mark cutoff as in the field.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.Positive.Normal
attribute [local irreducible] StablePAM.heat
variable {α β κ L b t l r H U H' U' H'' U'' : ℝ}
    {B F : ℝ × Plane → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
    (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (gB : Control t B H U) (gF : Control t F H' U')
    (gBF : Control t (fun a => B a + F a) H'' U'')

namespace CoupledBlock

lemma strict_add (τ β L b l r : ℝ) (B F : ℝ × Plane → ℝ) (n : ℕ) :
    strictKernel τ β L b l r (fun a => B a + F a) n =
      strictKernel τ β L b l r B n + strictKernel τ β L b l r F n := by
  funext p
  by_cases hp : retained n τ (β*L) b l r (clockRow p) (sizeRow β p)
  · simp only [Pi.add_apply,strictKernel_eq hp,add_mul]
  simp only [Pi.add_apply,strictKernel_zero hp,add_zero]

lemma term_add (a : Slab t l r) (n : ℕ) :
    (h.square gBF a le_rfl n).variableL2 hN =
      (h.square gB a le_rfl n).variableL2 hN + (h.square gF a le_rfl n).variableL2 hN := by
  unfold Ordered.Square.variableL2
  rw [← map_add,← MemLp.toLp_add]
  exact congrArg _ (MemLp.toLp_congr _ _ (EventuallyEq.of_eq (strict_add ..)))

omit [IsProbabilityMeasure P] in
lemma variance_inner {X : Ω → ℝ} {Z : Lp ℝ 2 P} (he : ⇑Z =ᵐ[P] X) :
    Normal.v P X = inner ℝ Z Z := by
  rw [Ordered.inner_eq_integral]
  exact integral_congr_ae (he.mono fun _ hω => by simp only [hω,sq])

omit [IsProbabilityMeasure P] in
lemma inner_update (Z : ℕ → Lp ℝ 2 P) (Y : Lp ℝ 2 P) (m : ℕ) (hm : 1 ≤ m)
    (ho : ∀ n, n ≠ 0 → inner ℝ (Z n) Y = 0) :
    let X := ∑ n ∈ Finset.range m, Z n
    inner ℝ (X+Y) (X+Y) =
      inner ℝ X X + (inner ℝ (Z 0+Y) (Z 0+Y) - inner ℝ (Z 0) (Z 0)) := by
  intro X
  have he : inner ℝ X Y = inner ℝ (Z 0) Y := by
    rw [show X = _ from rfl,sum_inner]
    exact Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm) fun n _ hn => ho n hn
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm X Y,he]
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm (Z 0) Y]
  ring

lemma term_first (a : Slab t l r) :
    Normal.v P (term hN h gB a le_rfl 0) = area B l r * strictMass 0 κ (β*L) (2-α) b := by
  have he := term_v_bounds hN h gB a le_rfl 0
  simp only [Nat.cast_zero,zero_mul,mul_zero,sub_zero] at he
  exact le_antisymm he.2 he.1

include gBF in
lemma block_variance (a : Slab t l r) (m : ℕ) (hm : 1 ≤ m) :
    Normal.v P (fun ω => block hN h gB a le_rfl m ω + block hN h gF a le_rfl 1 ω) =
      Normal.v P (block hN h gB a le_rfl m) +
        strictMass 0 κ (β*L) (2-α) b * (area (fun x => B x + F x) l r - area B l r) := by
  let Z (n : ℕ) := (h.square gB a le_rfl n).variableL2 hN
  let Y := (h.square gF a le_rfl 0).variableL2 hN
  let X := ∑ n ∈ Finset.range m, Z n
  have hx : ⇑X =ᵐ[P] block hN h gB a le_rfl m := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range m) Z] with ω hω
    simp only [X,hω,Finset.sum_apply]
    rfl
  have hxy : ⇑(X+Y) =ᵐ[P] fun ω =>
      block hN h gB a le_rfl m ω + block hN h gF a le_rfl 1 ω := by
    filter_upwards [Lp.coeFn_add X Y,hx] with ω hω hx'
    rw [hω,Pi.add_apply,hx']
    simp only [block,Finset.sum_range_one]
    rfl
  have h0 : inner ℝ (Z 0) (Z 0) = area B l r * strictMass 0 κ (β*L) (2-α) b :=
    (variance_inner (X:=term hN h gB a le_rfl 0) EventuallyEq.rfl).symm.trans
      (term_first hN h gB a)
  have h1 : inner ℝ (Z 0+Y) (Z 0+Y) =
      area (fun x => B x + F x) l r * strictMass 0 κ (β*L) (2-α) b := by
    rw [show Z 0+Y = _ from (term_add hN h gB gF gBF a 0).symm]
    exact (variance_inner (X:=term hN h gBF a le_rfl 0) EventuallyEq.rfl).symm.trans
      (term_first hN h gBF a)
  have ho (n : ℕ) (hn : n ≠ 0) : inner ℝ (Z n) Y = 0 :=
    Ordered.integralL2_orthogonal hN (Nat.succ_ne_succ_iff.mpr hn) _ _
  rw [variance_inner hxy,variance_inner hx,inner_update Z Y m hm ho,h1,h0]
  ring

include gBF in
lemma part_variance (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (hm : 1 ≤ m) (j : Fin J) :
    Normal.v P (fun ω => part hN h gB ht m j ω + part hN h gF ht 1 j ω) =
      Normal.v P (part hN h gB ht m j) + coefficient 1 κ (β*L) (2-α) b *
        (area (fun x => B x + F x) (leftTime t j) (rightTime t j) -
         area B (leftTime t j) (rightTime t j)) := by
  unfold part
  simp_rw [← mul_add]
  rw [v_scale,v_scale,block_variance hN h gB gF gBF (segment ht j) m hm,inv_pow,
    Real.sq_sqrt (mul_nonneg h.strength h.tau.le),coefficient,totalMass,Finset.sum_range_one]
  ring

lemma independent (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    iIndepFun (fun (j : Fin J) ω => part hN h gB ht m j ω + part hN h gF ht 1 j ω) P := by
  let A (j : Fin J) : Set (Atom Plane) := Prod.fst ⁻¹' Set.Ioo (leftTime t j) (rightTime t j)
  refine Ordered.determined_independent (U := A) hN (fun _ =>
    measurable_fst measurableSet_Ioo) ?_ fun j =>
      ((Ordered.Determined.const _).mul (block_local hN h gB (segment ht j) le_rfl m)).add
        ((Ordered.Determined.const _).mul (block_local hN h gF (segment ht j) le_rfl 1))
  exact fun _ _ h => Set.disjoint_left.mpr fun _ ha hb =>
    Set.disjoint_left.mp (segments_disjoint ht J h) ha hb

lemma centered (ht : 0 ≤ t) (m : ℕ) {J : ℕ} [NeZero J] (j : Fin J) :
    Centered P (fun ω => part hN h gB ht m j ω + part hN h gF ht 1 j ω) :=
  (part_centered hN h gB ht m j).add (part_centered hN h gF ht 1 j)

lemma variance_sum (ht : 0 ≤ t) (m J : ℕ) [NeZero J] :
    Normal.v P (fun ω => restricted hN h gB ht m J ω + restricted hN h gF ht 1 J ω) =
      ∑ j : Fin J, Normal.v P (fun ω => part hN h gB ht m j ω + part hN h gF ht 1 j ω) := by
  unfold restricted
  simp_rw [← Finset.sum_add_distrib]
  exact (Centered.sums_indep (centered hN h gB gF ht m)
    (independent hN h gB gF ht m J) Finset.univ).1

end CoupledBlock

include gBF in
theorem coupled_variance (ht : 0 ≤ t) (m J : ℕ) [NeZero J] (hm : 1 ≤ m) :
    Normal.v P (fun ω => restricted hN h gB ht m J ω + restricted hN h gF ht 1 J ω) =
      Normal.v P (restricted hN h gB ht m J) + coefficient 1 κ (β*L) (2-α) b *
        (area (fun x => B x + F x) 0 t - area B 0 t) := by
  rw [CoupledBlock.variance_sum,restricted_v]
  simp_rw [CoupledBlock.part_variance hN h gB gF gBF ht m hm]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    gBF.area_sum ht,gB.area_sum ht]

end NonlinearEW.Positive
