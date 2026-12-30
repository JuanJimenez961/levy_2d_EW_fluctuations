import NonlinearEW.OrderedProductMoment

/-!
# Lower bound on the full mixed moment

The proof inducts over the time blocks while keeping an arbitrary
product of later homogeneous terms as a test. Expanding one factor
either skips the current block or appends a new earlier homogeneous
term to that test. No sum over subsets or separation remainder is
needed.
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

omit [IsProbabilityMeasure P] in
private theorem expand_one {W Z Y V : Ω → ℝ} {U : ℕ → Ω → ℝ} {C d : ℝ}
    (hv : ∀ ω, V ω = ∑ i ∈ Finset.range m, U i ω)
    (hv' : v P V = ∑ i ∈ Finset.range m, v P (U i))
    (h₀ : Integrable (fun ω => W ω * Z ω * Y ω) P)
    (h₁ : C ≤ ∫ ω, W ω * Z ω * Y ω ∂P)
    (hi : ∀ i ∈ Finset.range m,
      Integrable (fun ω => W ω * U i ω * Z ω * Y ω) P ∧
        C * (d * v P (U i)) ≤ ∫ ω, W ω * U i ω * Z ω * Y ω ∂P) :
    C * (1 + d * v P V) ≤ ∫ ω, W ω * (Z ω * (1 + V ω)) * Y ω ∂P := by
  have he (ω : Ω) :
      W ω * (Z ω * (1 + V ω)) * Y ω =
        W ω * Z ω * Y ω + ∑ i ∈ Finset.range m, W ω * U i ω * Z ω * Y ω := by
    rw [hv,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
    ring
  simp_rw [he]
  have hg := fun i h => (hi i h).1
  rw [integral_add h₀ (integrable_finsetSum _ hg),integral_finsetSum _ hg,
    hv',mul_add,mul_one,Finset.mul_sum,Finset.mul_sum]
  exact add_le_add h₁ (Finset.sum_le_sum fun i hii => (hi i hii).2)

namespace Arrangement

theorem cross_test (hY : SecondSeries (intensity 2 α) t
    (flatKernel α β (globalCap β M t) t x)) (m J : ℕ)
    (w : Witness α β (globalCap β M t) b t (cutAt t K J) x k F) :
    passRate (2-α) b ^ (k+1) * v P (w.sq.variableL2 hN) *
      vProduct P (h.rowSum hN x m) (passRate (2-α) b ^ m) J ≤
      ∫ ω, w.sq.variableL2 hN ω * productOf (h.rowSum hN x m) J ω * hY.value hN ω ∂P := by
  induction J generalizing k F with
  | zero =>
    simp only [vProduct,Finset.range_zero,Finset.prod_empty,mul_one,productOf_zero]
    exact w.pairing h.horizon.le hY hN
  | succ J ih =>
    have ha := scaleAt_pos h.horizon K J
    have hat := scaleAt_le h.horizon h.width J
    have wp : Witness α β (globalCap β M t) b t
        (entryTime t (scaleAt t K J) K) x k F := by rwa [← cutAt_step]
    have wm := w.weaken (cutAt_mono h.horizon h.width (Nat.le_succ J))
    let d := passRate (2-α) b
    have hd : 0 ≤ d := (passRate_pos ..).le
    let c := vProduct P (h.rowSum hN x m) (d^m) J
    have hc : 0 ≤ c := vProduct_nonneg P _ (pow_nonneg hd m) J
    rw [productOf_succ,vProduct,Finset.prod_range_succ,← mul_assoc]
    refine expand_one (h.patch_sum hN ha x m) (h.patch_variance hN ha x m)
      (wm.product_integrable h hN (hY.value_memLp hN) m) (ih wm) ?_
    intro i hi
    have wa := wp.append h hat (h.square ha x i)
    have he : (fun ω => wa.sq.variableL2 hN ω * productOf (h.rowSum hN x m) J ω *
        hY.value hN ω) =ᵐ[P]
        fun ω => w.sq.variableL2 hN ω * h.layer hN ha x i ω *
          productOf (h.rowSum hN x m) J ω * hY.value hN ω :=
      ((wp.with_layer h hN ha hat i).mul EventuallyEq.rfl).mul EventuallyEq.rfl
    refine ⟨(wa.product_integrable h hN (hY.value_memLp hN) m).congr he,?_⟩
    rw [← integral_congr_ae he]
    refine le_trans ?_ (ih wa)
    rw [wp.v_layer h hN ha hat i,show k+(i+1)+1 = k+1+(i+1) by omega,pow_add _ (k+1) (i+1)]
    change d^(k+1) * v P (w.sq.variableL2 hN) * c * (d^m * v P (h.layer hN ha x i)) ≤
      d^(k+1) * d^(i+1) * (v P (w.sq.variableL2 hN) * v P (h.layer hN ha x i)) * c
    have hv := v_nn P (w.sq.variableL2 hN)
    have hu := v_nn P (h.layer hN ha x i)
    have hp : d^m ≤ d^(i+1) :=
      pow_le_pow_of_le_one hd (passRate_le ..) (Finset.mem_range.mp hi)
    exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ d^(k+1) *
      v P (w.sq.variableL2 hN) * c * v P (h.layer hN ha x i) by positivity)).trans_eq
        (by ring) |>.trans' (le_of_eq (by ring))

theorem cross (hY : SecondSeries (intensity 2 α) t
    (flatKernel α β (globalCap β M t) t x)) (m J : ℕ) :
    passRate (2-α) b * vProduct P (h.rowSum hN x m) (passRate (2-α) b ^ m) J ≤
      ∫ ω, productOf (h.rowSum hN x m) J ω * hY.value hN ω ∂P := by
  let w := Witness.one α β (globalCap β M t) b t (cutAt t K J) x
  have he : v P (w.sq.variableL2 hN) = 1 := by
    rw [v,w.sq.variance]
    simp
  have hx := h.cross_test hN hY m J w
  rw [he,mul_one,pow_one] at hx
  refine hx.trans_eq (integral_congr_ae ?_)
  filter_upwards [w.sq.zero_ae hN] with ω hω
  simp only [hω,one_mul]

end Arrangement
end NonlinearEW.Ordered
