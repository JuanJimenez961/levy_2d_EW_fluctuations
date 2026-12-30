import NonlinearEW.OrderedLipCost

/-!
# Tensorization of the Lipschitz estimate

The moment cost is exponential in the sum of the excess second
moments. The induction can add coordinates in any order.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive.Normal (v q Centered v_nn q_nn target)
open IndependentArray (logLaw)
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Ω → ℝ} {W Z : Ξ → ℝ} {f : ℝ → ℝ} {A B c d e : ℝ}
variable {ι : Type*} {T : ι → Ω → ℝ} {N : ι → Ξ → ℝ} {a r : ι → ℝ}

structure Energy (P : Measure Ω) (X : Ω → ℝ) (A : ℝ) : Prop where
  meas : Measurable X
  sq : MemLp X 2 P
  second : v P X = 1+A

lemma Energy.shifted (h : Centered P X) :
    Energy P (fun ω => 1+X ω) (v P X) :=
  ⟨measurable_const.add h.meas,(centered_shifted h).1,(centered_shifted h).2⟩

omit [IsProbabilityMeasure P] in
lemma Energy.abs_le (h : Energy P X A) : v P X ≤ exp A := by
  rw [h.second,add_comm]
  exact add_one_le_exp _

lemma Energy.expect (h : Energy P X A) (hA : 0 ≤ A) :
    (∫ ω, |X ω| ∂P) ≤ exp A :=
  Positive.Normal.integral_abs_le (h.sq.integrable (by norm_num)) h.sq.integrable_sq
    (exp_pos _) (h.abs_le.trans (by
      rw [_root_.sq]
      exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr hA)))

omit [IsProbabilityMeasure P] in
lemma energy_prod_meas (he : ∀ i, Energy P (T i) (a i)) (S : Finset ι) :
    Measurable (∏ i ∈ S, T i) := by
  simp only [show (∏ i ∈ S, T i) = fun ω => ∏ i ∈ S, T i ω by
    funext ω; rw [Finset.prod_apply]]
  exact Finset.measurable_prod _ fun i _ => (he i).meas

theorem energy_prod (hi : iIndepFun T P) (he : ∀ i, Energy P (T i) (a i)) (S : Finset ι) :
    MemLp (∏ i ∈ S, T i) 2 P ∧ v P (∏ i ∈ S, T i) = ∏ i ∈ S, (1+a i) ∧
      v P (∏ i ∈ S, T i) ≤ exp (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,Finset.sum_empty]
    exact ⟨memLp_const _,by simp [v],by simp [v]⟩
  | @insert i S hiS ih =>
    rw [Finset.prod_insert hiS,Finset.prod_insert hiS,Finset.sum_insert hiS,exp_add]
    have h := (hi.indepFun_finsetProd_of_notMem (fun j => (he j).meas) hiS).symm
    have hl := independent_square h (he i).sq ih.1
    refine ⟨hl.1,hl.2.trans ?_,hl.2.trans_le ?_⟩
    · rw [(he i).second,ih.2.1]
    exact mul_le_mul (he i).abs_le ih.2.2 (v_nn ..) (exp_pos _).le

theorem energy_expect (hi : iIndepFun T P) (he : ∀ i, Energy P (T i) (a i))
    (ha : ∀ i, 0 ≤ a i) (S : Finset ι) :
    (∫ ω, |(∏ i ∈ S, T i) ω| ∂P) ≤ exp (∑ i ∈ S, a i) := by
  have hh := energy_prod hi he S
  refine Positive.Normal.integral_abs_le (hh.1.integrable (by norm_num)) hh.1.integrable_sq
    (exp_pos _) (hh.2.2.trans ?_)
  rw [sq]
  exact le_mul_of_one_le_right (exp_pos _).le
    (one_le_exp_iff.mpr (Finset.sum_nonneg fun i _ => ha i))

theorem LipCost.tensor (ht : iIndepFun T P) (hn : iIndepFun N Q)
    (hx : ∀ i, Energy P (T i) (a i)) (hy : ∀ i, Energy Q (N i) (a i))
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, LipCost P (T i) Q (N i) (r i))
    (S : Finset ι) :
    LipCost P (∏ i ∈ S, T i) Q (∏ i ∈ S, N i) (exp (∑ i ∈ S, a i) * ∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro f _; simp
  | @insert i S hi ih =>
    have hp := (ht.indepFun_finsetProd_of_notMem (fun j => (hx j).meas) hi).symm
    have hq := (hn.indepFun_finsetProd_of_notMem (fun j => (hy j).meas) hi).symm
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Finset.sum_insert hi,exp_add]
    refine ((hc i).multiply ih hp hq (hx i).meas (energy_prod_meas hx S) (hy i).meas
      (energy_prod_meas hy S) ((hx i).sq.integrable (by norm_num))
      ((energy_prod ht hx S).1.integrable (by norm_num))
      ((hy i).sq.integrable (by norm_num))
      ((energy_prod hn hy S).1.integrable (by norm_num)) (exp_pos _) (exp_pos _)
      (energy_expect ht hx ha S) ((hy i).expect (ha i))).mono ?_
    rw [mul_add (exp (a i) * _),← mul_assoc (exp (a i)),mul_assoc (exp (a i)) _ (r i)]
    exact add_le_add (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le (hr i))
      (one_le_exp_iff.mpr (ha i))) le_rfl

end Rate
end NonlinearEW.Ordered
