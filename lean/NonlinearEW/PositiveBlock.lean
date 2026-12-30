import NonlinearEW.PositiveBlockTerm

/-!
# A finite block of strictly retained chaoses

Orthogonality controls the sum of variances. The bound for the fourth
moment needs only a geometric cost in the largest order.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal


def block (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) (ω : Ω) :=
  ∑ n ∈ Finset.range m, term hN h g a ht n ω

theorem block_centered (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) :
    Centered P (block hN h g a ht m) :=
  Centered.sum _ fun n _ => term_centered hN h g a ht n

theorem block_local (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) :
    Ordered.Determined N P (Prod.fst ⁻¹' Set.Ioo l r) (block hN h g a ht m) :=
  Ordered.Determined.sum fun n _ => term_local hN h g a ht n

theorem block_v (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) :
    Normal.v P (block hN h g a ht m) =
      ∑ n ∈ Finset.range m, Normal.v P (term hN h g a ht n) := by
  let Z (n : ℕ) := (h.square g a ht n).variableL2 hN
  calc
    _ = inner ℝ (∑ n ∈ Finset.range m, Z n) (∑ n ∈ Finset.range m, Z n) := by
      rw [Ordered.inner_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_finsetSum (Finset.range m) Z] with ω hω
      simp only [hω,Finset.sum_apply,sq]
      rfl
    _ = _ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum,sum_eq_single_of_mem i hi,Ordered.inner_eq_integral]
      · simp only [Normal.v,term,Z,sq]
      · exact fun j _ hj => Ordered.integralL2_orthogonal hN (Nat.succ_ne_succ_iff.mpr hj.symm) _ _

def totalMass (m : ℕ) (κ M τ b : ℝ) := ∑ n ∈ Finset.range m, strictMass n κ M τ b

theorem Setup.totalMass_nn (h : Setup α β κ L b) (m : ℕ) :
    0 ≤ totalMass m κ (β*L) (2-α) b :=
  Finset.sum_nonneg fun n _ => h.mass_nn n

theorem block_variance_bounds (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) :
    (area B l r - U * (m*fromLog (2-α) 1 b)) * totalMass m κ (β*L) (2-α) b ≤
      Normal.v P (block hN h g a ht m) ∧
    Normal.v P (block hN h g a ht m) ≤ area B l r * totalMass m κ (β*L) (2-α) b := by
  rw [block_v,totalMass,Finset.mul_sum,Finset.mul_sum]
  refine ⟨sum_le_sum fun i hi => le_trans ?_ (term_v_bounds hN h g a ht i).1,
    sum_le_sum fun i _ => (term_v_bounds hN h g a ht i).2⟩
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (fromLog_pos zero_lt_one _ _).le) g.energy) _) (h.mass_nn i)
  exact Nat.cast_le.mpr (Finset.mem_range.mp hi).le

theorem block_fourth (hN : SatisfiesMecke N P (intensity 2 α)) (h : Setup α β κ L b)
    (g : Control T B H U) (a : Slab T l r) (ht : T ≤ t) (m : ℕ) :
    q P (block hN h g a ht m) ≤
    1920^m * Normal.v P (block hN h g a ht m) *
      (Normal.v P (block hN h g a ht m) + fixedUpper κ (β*L) (2-α) b H m) := by
  let V := Normal.v P (block hN h g a ht m)
  let F := fixedUpper κ (β*L) (2-α) b H m
  have hF := h.fixedUpper_nn H m
  have hV := v_nn P (block hN h g a ht m)
  have he := block_v hN h g a ht m
  calc
    _ ≤ 8 ^ m * ∑ n ∈ Finset.range m, q P (term hN h g a ht n) := by
      unfold block
      simpa only [Finset.card_range] using Centered.q_sum (Z := term hN h g a ht)
        (Finset.range m) (fun n _ => term_centered hN h g a ht n)
    _ ≤ 8 ^ m * ∑ n ∈ Finset.range m, 240^m * (Normal.v P (term hN h g a ht n) * (V+F)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by positivity)
      have hnm := Finset.mem_range.mp hn
      have hv := v_nn P (term hN h g a ht n)
      have hv' : Normal.v P (term hN h g a ht n) ≤ V := by
        rw [show V = _ from he]
        exact single_le_sum (fun i _ => v_nn P (term hN h g a ht i)) hn
      refine (term_q hN h g a ht n).trans ?_
      rw [sq,← mul_add]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hnm)
        (mul_le_mul_of_nonneg_left (add_le_add hv' (h.fixedUpper_mono H hnm)) hv)
        (mul_nonneg hv (add_nonneg hv (h.fixedUpper_nn ..))) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum,← Finset.sum_mul,← he,show (1920:ℝ) = 8*240 by norm_num,mul_pow]
      unfold V F
      ring

end NonlinearEW.Positive
