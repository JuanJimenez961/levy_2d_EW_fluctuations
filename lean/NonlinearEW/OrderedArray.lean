import NonlinearEW.OrderedRowLimit

/-!
# Independent arrays and products of their variances

The variance of the sum has a finite limit, and the sum of fourth
moments tends to zero. Both hypotheses refer to the actual summands.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
open Real
variable {V δ ε d B : ℝ} {f : ℝ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {J : ℕ}

lemma log_var {y : ℝ} (hy : 0 ≤ y) :
    y-y^2 ≤ log (1+y) ∧ log (1+y) ≤ y := by
  refine ⟨le_trans ?_ (le_log_one_add_of_nonneg hy),?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [show 0 ≤ y^3 by positivity]
  · simpa using Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)

lemma variance_control (hc : ∀ j, Centered P (Z j)) (hd : 0 ≤ d) (J : ℕ) :
    d * (∑ j ∈ Finset.range J, v P (Z j)) - d^2 * (∑ j ∈ Finset.range J, q P (Z j)) ≤
      log (vProduct P Z d J) ∧
    log (vProduct P Z d J) ≤ d * ∑ j ∈ Finset.range J, v P (Z j) := by
  have hv (j : ℕ) := mul_nonneg hd (v_nn P (Z j))
  rw [vProduct,log_prod (fun j _ => ne_of_gt (by have := hv j; positivity)),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun j _ => le_trans ?_ (log_var (hv j)).1,
    Finset.sum_le_sum fun j _ => (log_var (hv j)).2⟩
  rw [mul_pow]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hc j).v_sq_le_q (sq_nonneg _)) _

lemma indep_product (hc : ∀ j, Centered P (Z j)) (hi : iIndepFun Z P) (J : ℕ) :
    MemLp (productOf Z J) 2 P ∧ v P (productOf Z J) = vProduct P Z 1 J := by
  induction J with
  | zero =>
    rw [productOf_zero]
    exact ⟨memLp_const _,by simp [v,vProduct]⟩
  | succ J ih =>
    let Y (j : ℕ) (ω : Ω) := 1 + Z j ω
    have hm (j) : Measurable (Y j) := measurable_const.add (hc j).meas
    have hI : iIndepFun Y P := hi.comp (fun _ x => 1+x)
      (fun _ => measurable_const.add measurable_id)
    have hp : productOf Z J = ∏ j ∈ Finset.range J, Y j := by
      ext ω
      simp [productOf,Finset.prod_apply,Y]
    have hx : IndepFun (productOf Z J) (Y J) P := by
      rw [hp]
      exact hI.indepFun_finsetProd_of_notMem hm Finset.notMem_range_self
    have hy : MemLp (Y J) 2 P ∧ v P (Y J) = 1 + v P (Z J) := centered_shifted (hc J)
    have hh := independent_square hx ih.1 hy.1
    rw [productOf_succ]
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [ih.2,hy.2]
    simp only [vProduct,Finset.prod_range_succ,one_mul]

end NonlinearEW.Ordered
namespace NonlinearEW.Ordered
open Real
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → ℝ} {J : ℕ → ℕ} {V : ℝ}

structure IndependentArray (P : (n : ℕ) → Measure (Ω n))
    (Z : (n : ℕ) → ℕ → Ω n → ℝ) (J : ℕ → ℕ) (V : ℝ) : Prop where
  meas : ∀ n j, Measurable (Z n j)
  centered : ∀ᶠ n in atTop, ∀ j, Centered (P n) (Z n j)
  indep : ∀ᶠ n in atTop, iIndepFun (Z n) (P n)
  variance : Tendsto (fun n => ∑ j ∈ Finset.range (J n), v (P n) (Z n j)) atTop (𝓝 V)
  fourth : Tendsto (fun n => ∑ j ∈ Finset.range (J n), q (P n) (Z n j)) atTop (𝓝 0)

namespace IndependentArray
variable (h : IndependentArray P Z J V)
include h

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma product_meas (n) : Measurable (productOf (Z n) (J n)) :=
  Finset.measurable_prod _ (fun j _ => measurable_const.add (h.meas n j))

omit [∀ n, IsProbabilityMeasure (P n)] in
lemma nonneg : 0 ≤ V := ge_of_tendsto h.variance
  (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => v_nn ..)

lemma product_second : ∀ᶠ n in atTop, MemLp (productOf (Z n) (J n)) 2 (P n) ∧
    v (P n) (productOf (Z n) (J n)) = vProduct (P n) (Z n) 1 (J n) := by
  filter_upwards [h.centered,h.indep] with n hc hi using indep_product hc hi _

theorem vProduct_limit {d : ℕ → ℝ} (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (he : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n => vProduct (P n) (Z n) (d n) (J n)) atTop (𝓝 (exp V)) := by
  have hu := he.mul h.variance
  have hl := hu.sub ((he.pow 2).mul h.fourth)
  rw [one_mul] at hu
  rw [one_mul,mul_zero,sub_zero] at hl
  have hx : Tendsto (fun n => log (vProduct (P n) (Z n) (d n) (J n))) atTop (𝓝 V) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [h.centered,hd] with n hc hp using (variance_control hc hp _).1
    · filter_upwards [h.centered,hd] with n hc hp using (variance_control hc hp _).2
  refine (Real.continuous_exp.continuousAt.tendsto.comp hx).congr' ?_
  filter_upwards [hd] with n hp
  exact exp_log (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hp (v_nn _ _)))

theorem product_limit :
    Tendsto (fun n => v (P n) (productOf (Z n) (J n))) atTop (𝓝 (exp V)) := by
  refine (h.vProduct_limit (Eventually.of_forall fun _ => zero_le_one)
    tendsto_const_nhds).congr' ?_
  filter_upwards [h.product_second] with n hn using hn.2.symm

end IndependentArray
end NonlinearEW.Ordered
