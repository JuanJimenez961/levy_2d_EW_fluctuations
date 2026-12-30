import NonlinearEW.PositiveNormalMoments

/-!
# Moments of independent sums
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {ι : Type*} {Z : ι → Ω → ℝ} {f : ℝ → ℝ} {ε : ℝ}

omit [IsProbabilityMeasure P] in
theorem indep_sum (h : iIndepFun Z P) (hm : ∀ i, Measurable (Z i))
    {i : ι} {S : Finset ι} (hi : i ∉ S) :
    IndepFun (Z i) (fun ω => ∑ j ∈ S, Z j ω) P := by
  have he : (fun ω => ∑ j ∈ S, Z j ω) = ∑ j ∈ S, Z j := by
    funext ω
    rw [Finset.sum_apply]
  rw [he]
  exact (h.indepFun_finsetSum_of_notMem hm hi).symm

namespace Centered

theorem v_add_indep (hX : Centered P X) (hY : Centered P Y) (h : IndepFun X Y P) :
    v P (fun ω => X ω + Y ω) = v P X + v P Y := by
  have h0 := h.integral_mul_eq_mul_integral hX.meas.aestronglyMeasurable
    hY.meas.aestronglyMeasurable
  rw [hX.zero,hY.zero,zero_mul] at h0
  have he (ω) : (X ω+Y ω)^2 = (X ω^2 + Y ω^2) + 2*(X*Y) ω := by
    rw [Pi.mul_apply]; ring
  unfold v
  simp_rw [he]
  rw [integral_add (hX.second.fun_add hY.second) ((h.integrable_mul hX.int hY.int).const_mul _),
    integral_add hX.second hY.second,integral_const_mul,h0,mul_zero,add_zero]

theorem q_add_indep (hX : Centered P X) (hY : Centered P Y) (h : IndepFun X Y P) :
    q P (fun ω => X ω + Y ω) = q P X + q P Y + 6*v P X*v P Y := by
  have h31 : IndepFun (fun ω => X ω ^ 3) Y P :=
    h.comp (measurable_id.pow_const (3:ℕ)) measurable_id
  have h13 : IndepFun X (fun ω => Y ω ^ 3) P :=
    h.comp measurable_id (measurable_id.pow_const (3:ℕ))
  have h22 : IndepFun (fun ω => X ω ^ 2) (fun ω => Y ω ^ 2) P :=
    h.comp (measurable_id.pow_const (2:ℕ)) (measurable_id.pow_const (2:ℕ))
  let A := (fun ω => X ω ^ 3) * Y
  let B := X * (fun ω => Y ω ^ 3)
  let C := (fun ω => X ω ^ 2) * (fun ω => Y ω ^ 2)
  have hA : Integrable A P := h31.integrable_mul hX.third hY.int
  have hB : Integrable B P := h13.integrable_mul hX.int hY.third
  have hC : Integrable C P := h22.integrable_mul hX.second hY.second
  have iA : (∫ ω, A ω ∂P) = 0 :=
    (h31.integral_mul_eq_mul_integral hX.third.1 hY.int.1).trans (by rw [hY.zero,mul_zero])
  have iB : (∫ ω, B ω ∂P) = 0 :=
    (h13.integral_mul_eq_mul_integral hX.int.1 hY.third.1).trans (by rw [hX.zero,zero_mul])
  have iC : (∫ ω, C ω ∂P) = v P X * v P Y :=
    h22.integral_mul_eq_mul_integral hX.second.1 hY.second.1
  have he (ω) : (X ω+Y ω)^4 =
      (X ω^4 + Y ω^4) + (4 * (A ω + B ω) + 6 * C ω) := by
    simp only [A,B,C,Pi.mul_apply]; ring
  unfold q
  simp_rw [he]
  rw [integral_add (hX.fourth.fun_add hY.fourth)
      (((hA.fun_add hB).const_mul _).fun_add (hC.const_mul _)),
    integral_add hX.fourth hY.fourth,
    integral_add ((hA.fun_add hB).const_mul _) (hC.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hA hB,iA,iB,iC]
  ring

theorem sums_indep (hZ : ∀ i, Centered P (Z i)) (h : iIndepFun Z P) (S : Finset ι) :
    v P (fun ω => ∑ i ∈ S, Z i ω) = (∑ i ∈ S, v P (Z i)) ∧
    q P (fun ω => ∑ i ∈ S, Z i ω) ≤ 3 * (∑ i ∈ S, v P (Z i)) ^ 2 + ∑ i ∈ S, q P (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [v,q]
  | @insert i S hi ih =>
    have hs := sum S (fun j _ => hZ j)
    have hd := indep_sum h (fun j => (hZ j).meas) hi
    simp only [Finset.sum_insert hi,(hZ i).v_add_indep hs hd,ih.1,
      (hZ i).q_add_indep hs hd,true_and]
    nlinarith [ih.2,sq_nonneg (v P (Z i))]

theorem v_sq_le_q (hX : Centered P X) : v P X ^ 2 ≤ q P X := by
  have h : 0 ≤ ∫ ω, X ω ^ 4 - 2*v P X*X ω ^ 2 + v P X ^ 2 ∂P :=
    integral_nonneg fun ω => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (X ω ^ 2 - v P X)]
  rw [integral_add (by exact hX.fourth.sub (hX.second.const_mul _)) (integrable_const _),
    integral_sub hX.fourth (hX.second.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h
  change 0 ≤ q P X - 2*v P X*v P X + v P X ^ 2 at h
  nlinarith

end Centered
end NonlinearEW.Positive.Normal
