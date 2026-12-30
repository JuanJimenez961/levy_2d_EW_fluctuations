import NonlinearEW.OrderedEnvelope

/-!
# The actual triangular array on the original Poisson spaces

At the unneeded initial indices, where deterministic slack has not yet
been obtained, the auxiliary array is zero. Eventually it is exactly the
strict compensated sum in every block.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (A C U radius critical subcritical strictMass totalMass zParam
  fromLog fixedUpper Region minimumCap)
open Real
variable {z g G ρ τ t b K M : ℝ} {m n i j J : ℕ}
  {α β κ : ℕ → ℝ}
open NonlinearEW.Positive (Plane)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Atom Plane)} [∀ n, IsSFiniteKernel (N n)]
  (h : Approach α β κ g) (D : Design t M K b)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))

lemma hard_gap_limit (hb : 0 < b) :
    Tendsto (fun τ : ℝ => exp (-(b/τ))) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Function.comp_def,div_eq_mul_inv] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hb))

lemma passRate_limit (hb : 0 < b) : Tendsto (fun τ => passRate τ b) (𝓝[>] 0) (𝓝 1) := by
  have hm : Tendsto (fun τ => markLimit τ b) (𝓝[>] 0) atTop := by
    refine (Real.tendsto_exp_atTop.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hb))).congr fun τ => ?_
    simp only [comp_apply,markLimit,div_eq_mul_inv,mul_inv,mul_assoc]
  simpa only [passRate,comp_apply,sub_zero] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp hm))

namespace Approach
include h

lemma gap (hb : 0 < b) :
    Tendsto (fun n => fromLog (duration α n) 1 b) atTop (𝓝 0) := by
  simpa only [fromLog,one_mul,Function.comp_def] using (hard_gap_limit hb).comp h.tau_right

lemma pass (hb : 0 < b) :
    Tendsto (fun n => passRate (duration α n) b) atTop (𝓝 1) :=
  (passRate_limit hb).comp h.tau_right

include D

lemma leading_ratio (m : ℕ) :
    Tendsto (fun n => maxRatio (α n) (κ n) t M K b m) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => zParam (localLambda (α n) (κ n) t) M (duration α n))
      atTop (𝓝 (g/(4*π))) := by
    refine (h.slope D.horizon D.cap_pos).congr fun n => ?_
    rw [bandSlope,Real.mul_rpow D.horizon.le D.cap_pos.le,localLambda,zParam,duration,mul_assoc]
  have hg := ((hard_gap_limit D.margin).comp h.tau_right)
  have hc := (((((hz.const_mul 8).const_add 1).const_mul (M^2)).pow m).const_mul
    (endBound K ^ 2)).mul hg
  have hs := (h.top_mass D m).const_mul (K/(4*π))
  simpa only [maxRatio,maxSecond,fixedUpper,duration,comp_apply,mul_zero,zero_add] using
    (hs.add hc).const_mul (1920^m)

lemma mass_bracket (m : ℕ) :
    Tendsto (fun n => (K/(4*π) - sliceBound K * (m*fromLog (duration α n) 1 b)) *
      ∑ j ∈ Finset.range (countBlocks (duration α n)),
        localMass (α n) (κ n) t M K b m j) atTop (𝓝 (captured g K b m)) ∧
    Tendsto (fun n => K/(4*π) * ∑ j ∈ Finset.range (countBlocks (duration α n)),
      localMass (α n) (κ n) t M K b m j) atTop (𝓝 (captured g K b m)) := by
  have hm := h.summed_mass D m
  have hg := ((h.gap D.margin).const_mul (m:ℝ)).const_mul (sliceBound K)
  constructor
  · simpa only [mul_zero,sub_zero,limitMass_eq] using
      ((tendsto_const_nhds (x:=K/(4*π))).sub hg).mul hm
  · simpa only [limitMass_eq] using hm.const_mul (K/(4*π))

end Approach

open Classical in
def tests (_D : Design t M K b) (_h : Approach α β κ g)
    (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n))) (x : Plane) (m : ℕ)
    (n j : ℕ) : Ω n → ℝ :=
  if h' : Arrangement (α n) (β n) (κ n) t M K b then h'.rowSum (hN n) x m j else 0

def depth (α : ℕ → ℝ) (n : ℕ) := countBlocks (duration α n)

namespace Approach

lemma tests_eq (x : Plane) (m : ℕ) {n : ℕ} (ha : Arrangement (α n) (β n) (κ n) t M K b) :
    tests D h hN x m n = ha.rowSum (hN n) x m := by
  funext j
  simp [tests,ha]

lemma tests_meas (x : Plane) (m n j : ℕ) : Measurable (tests D h hN x m n j) := by
  unfold tests
  split
  next ha => exact (ha.row_centered (hN n) x m j).meas
  exact measurable_const

theorem variance (x : Plane) (m : ℕ) :
    Tendsto (fun n => ∑ j ∈ Finset.range (depth α n), v (P n) (tests D h hN x m n j))
      atTop (𝓝 (captured g K b m)) := by
  obtain ⟨hl,hu⟩ := h.mass_bracket D m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.arranged D] with n ha
    rw [h.tests_eq D hN x m ha]
    exact (ha.sum_bounds (hN n) x m (depth α n)).1
  · filter_upwards [h.arranged D] with n ha
    rw [h.tests_eq D hN x m ha]
    exact (ha.sum_bounds (hN n) x m (depth α n)).2

theorem fourth (x : Plane) (m : ℕ) :
    Tendsto (fun n => ∑ j ∈ Finset.range (depth α n), q (P n) (tests D h hN x m n j))
      atTop (𝓝 0) := by
  have hu := (h.leading_ratio D m).mul (h.variance D hN x m)
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => q_nn ..) ?_
  filter_upwards [h.arranged D] with n ha
  rw [h.tests_eq D hN x m ha]
  exact ha.sum_fourth (hN n) x m (depth α n)

end Approach
end NonlinearEW.Ordered
