import NonlinearEW.OrderedPatch

/-!
# Disjoint logarithmic time blocks

A log-width K block is followed by a gap of log-width one. Thus the
next block starts exactly at the release time required by the margin
calculation. The block variables have mutual independence, including
when their number or the polynomial cutoff varies.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (Plane Setup Control Slab area strictMass totalMass fixedUpper fromLog)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
attribute [local irreducible] heat blockTerm Arrangement.layer Arrangement.patch
variable {α β κ τ M L a t b K d : ℝ}
  {n k l i j m J : ℕ} {x : Plane} {s r : ℝ} {F : Path Plane → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
  (h : Arrangement α β κ t M K b) (hN : SatisfiesMecke N P (intensity 2 α))

def scaleAt (t K : ℝ) (j : ℕ) := t * Real.exp (-(K+1) * j)
def cutAt (t K : ℝ) (j : ℕ) := t - scaleAt t K j
def slit (t K : ℝ) (j : ℕ) : Set (Atom Plane) :=
  Prod.fst ⁻¹' Ioo (cutAt t K j) (cutAt t K (j+1))

lemma scaleAt_pos (ht : 0 < t) (K : ℝ) (j : ℕ) : 0 < scaleAt t K j :=
  mul_pos ht (Real.exp_pos _)

lemma scaleAt_le (ht : 0 < t) (hK : 0 ≤ K) (j : ℕ) : scaleAt t K j ≤ t :=
  mul_le_of_le_one_right ht.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))

lemma cutAt_lt (ht : 0 < t) (K : ℝ) (j : ℕ) : cutAt t K j < t :=
  sub_lt_self _ (scaleAt_pos ht K j)

lemma cutAt_step (t K : ℝ) (j : ℕ) :
    cutAt t K (j+1) = entryTime t (scaleAt t K j) K := by
  simp only [cutAt,entryTime,scaleAt,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

lemma cutAt_mono (ht : 0 < t) (hK : 0 ≤ K) : Monotone (cutAt t K) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [cutAt_step]
  exact entryTime_ge (scaleAt_pos ht _ _) _ hK

lemma slit_meas (t K : ℝ) (j : ℕ) : MeasurableSet (slit t K j) :=
  measurable_fst measurableSet_Ioo

lemma slit_disjoint (ht : 0 < t) (hK : 0 ≤ K) :
    Pairwise fun i j => Disjoint (slit t K i) (slit t K j) := by
  intro i j hij
  have aux {i j : ℕ} (hij : i < j) : Disjoint (slit t K i) (slit t K j) :=
    Set.disjoint_left.mpr fun _ hi hj =>
      lt_asymm (hi.2.trans_le (cutAt_mono ht hK (Nat.succ_le_of_lt hij))) hj.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h
  · exact (aux h).symm

def productOf (Z : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) :=
  ∏ j ∈ Finset.range J, (1 + Z j ω)

omit [MeasurableSpace Ω] in
@[simp] lemma productOf_zero (Z : ℕ → Ω → ℝ) : productOf Z 0 = fun _ => 1 := by
  funext ω
  simp [productOf]

omit [MeasurableSpace Ω] in
lemma productOf_succ (Z : ℕ → Ω → ℝ) (J : ℕ) :
    productOf Z (J+1) = fun ω => productOf Z J ω * (1 + Z J ω) := by
  funext ω
  simp [productOf,Finset.prod_range_succ]

def vProduct (P : Measure Ω) (Z : ℕ → Ω → ℝ) (d : ℝ) (J : ℕ) :=
  ∏ j ∈ Finset.range J, (1 + d * v P (Z j))

lemma vProduct_nonneg (P : Measure Ω) (Z : ℕ → Ω → ℝ) (hd : 0 ≤ d) (J : ℕ) :
    0 ≤ vProduct P Z d J :=
  Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one (mul_nonneg hd (v_nn ..))

namespace Arrangement

def rowSum (x : Plane) (m j : ℕ) := h.patch hN (scaleAt_pos h.horizon K j) x m

theorem row_centered (x : Plane) (m j : ℕ) : Centered P (h.rowSum hN x m j) :=
  h.patch_centered hN _ _ _

theorem row_local (x : Plane) (m j : ℕ) :
    Determined N P (slit t K j) (h.rowSum hN x m j) := by
  rw [slit,cutAt_step]
  exact h.patch_local hN _ _ _

theorem row_independent (x : Plane) (m : ℕ) : iIndepFun (h.rowSum hN x m) P :=
  determined_independent hN (slit_meas t K) (slit_disjoint h.horizon h.width) (h.row_local hN x m)

theorem product_local (x : Plane) (m J : ℕ) :
    Determined N P (past (cutAt t K J)) (productOf (h.rowSum hN x m) J) := by
  induction J with
  | zero => simpa using
      Determined.const (N:=N) (P:=P) (A:=past (cutAt t K 0)) 1
  | succ J ih =>
    have hm := cutAt_mono h.horizon h.width (Nat.le_succ J)
    have ha := ih.mono (past_meas _) (B:=past (cutAt t K (J+1))) (fun _ hz => lt_of_lt_of_le hz hm)
    have hb := (h.row_local hN x m J).mono (slit_meas ..) (B:=past (cutAt t K (J+1))) (fun _ hz => hz.2)
    rw [productOf_succ]
    exact ha.mul ((Determined.const 1).add hb)

theorem product_indep {Y : Ω → ℝ} (x : Plane) (m J : ℕ)
    (hy : Determined N P (future (cutAt t K J)) Y) :
    IndepFun (productOf (h.rowSum hN x m) J) Y P :=
  (h.product_local hN x m J).indep hy hN (past_meas _)
    (measurableSet_lt measurable_const measurable_fst)
    (Set.disjoint_left.mpr fun z ha hb => lt_asymm (show z.1 < cutAt t K J from ha) hb)

end Arrangement
end NonlinearEW.Ordered
