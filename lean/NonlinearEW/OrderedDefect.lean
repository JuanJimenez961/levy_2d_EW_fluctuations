import NonlinearEW.OrderedTests

/-!
# Cubic remainders and empirical second moments

An independent row whose fourth moments have small sum has small
cubic remainder in L¹ and concentrates its empirical second moment.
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

def cubes (Z : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range J, |Z j ω|^3

def squares (Z : ℕ → Ω → ℝ) (J : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range J, Z j ω ^ 2

omit [MeasurableSpace Ω] in
lemma cubes_nn (Z : ℕ → Ω → ℝ) (J : ℕ) (ω) : 0 ≤ cubes Z J ω :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma cubes_int (hc : ∀ j, Centered P (Z j)) (J) : Integrable (cubes Z J) P := by
  unfold cubes
  simp only [← abs_pow]
  exact integrable_finsetSum _ fun j _ => (hc j).third.abs

lemma squares_int (hc : ∀ j, Centered P (Z j)) (J) : Integrable (squares Z J) P :=
  integrable_finsetSum _ fun j _ => (hc j).second

lemma cube_estimate (hc : ∀ j, Centered P (Z j)) (J) (δ : ℝ) :
    2*δ * (∫ ω, cubes Z J ω ∂P) ≤
      δ^2 * (∑ j ∈ Finset.range J, v P (Z j)) + ∑ j ∈ Finset.range J, q P (Z j) := by
  let T (ω : Ω) := ∑ j ∈ Finset.range J, Z j ω ^ 4
  have ht : Integrable T P := integrable_finsetSum _ fun i _ => (hc i).fourth
  have hs := squares_int hc J
  have h (ω) : 2*δ * cubes Z J ω ≤ δ^2 * squares Z J ω + T ω := by
    simp only [cubes,squares,T,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hh := sq_nonneg (δ*|Z j ω| - |Z j ω|^2)
    rw [← sq_abs (Z j ω),show Z j ω ^ 4 = |Z j ω| ^ 4 by
      rw [← abs_pow,abs_of_nonneg (by positivity)]]
    nlinarith
  have he := integral_mono ((cubes_int hc J).const_mul _) ((hs.const_mul _).fun_add ht) h
  rw [integral_const_mul,integral_add (hs.const_mul _) ht,integral_const_mul] at he
  simpa only [squares,T,integral_finsetSum _ (fun j _ => (hc j).second),
    integral_finsetSum _ (fun j _ => (hc j).fourth),v,q] using he

theorem squares_estimate (hc : ∀ j, Centered P (Z j)) (hi : iIndepFun Z P)
    (hε : 0 < ε) (hq : (∑ j ∈ Finset.range J, q P (Z j)) ≤ ε^2) :
    (∫ ω, |squares Z J ω - V| ∂P) ≤ ε + |(∑ j ∈ Finset.range J, v P (Z j)) - V| := by
  let Y (j : ℕ) (ω : Ω) := Z j ω ^ 2
  have hm (j) : Measurable (Y j) := (hc j).meas.pow_const _
  have hl (j) : MemLp (Y j) 2 P := by
    refine (memLp_two_iff_integrable_sq (hm j).aestronglyMeasurable).mpr ?_
    simpa only [Y,← pow_mul] using (hc j).fourth
  have hI : iIndepFun Y P := hi.comp (fun _ x => x ^ (2:ℕ))
    (fun _ => measurable_id.pow_const _)
  have he : squares Z J = ∑ j ∈ Finset.range J, Y j := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  have hS : MemLp (squares Z J) 2 P := memLp_finsetSum _ fun j _ => hl j
  have hV : ∫ ω, squares Z J ω ∂P = ∑ j ∈ Finset.range J, v P (Z j) :=
    integral_finsetSum _ (fun j _ => (hc j).second)
  let c := ∫ ω, squares Z J ω ∂P
  have hv : v P (fun ω => squares Z J ω - c) ≤ ε^2 := by
    unfold v c
    rw [← variance_eq_integral hS.aestronglyMeasurable.aemeasurable,
      he,IndepFun.variance_sum (fun j _ => hl j) (fun _ _ _ _ hij => hI.indepFun hij)]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hq
    simpa only [q,Pi.pow_apply,Y,← pow_mul] using
      variance_le_expectation_sq (hm j).aestronglyMeasurable (μ:=P)
  have hd : MemLp (fun ω => squares Z J ω - c) 2 P := hS.sub (memLp_const c)
  have hd' := hd.integrable (by norm_num)
  have hp := Positive.Normal.integral_abs_le hd' hd.integrable_sq hε hv
  rw [← hV]
  refine (integral_mono ((squares_int hc J).sub (integrable_const V)).abs
    (hd'.abs.fun_add (integrable_const |c-V|)) (fun ω => abs_sub_le _ c _)).trans ?_
  rw [integral_add hd'.abs (integrable_const _),integral_const,probReal_univ,one_smul]
  exact add_le_add_left hp _

end NonlinearEW.Ordered
namespace NonlinearEW.Ordered.IndependentArray
open NonlinearEW.Positive.Normal (v q)
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → ℝ} {J : ℕ → ℕ} {V : ℝ}
    (h : IndependentArray P Z J V)
include h

theorem cubic :
    Tendsto (fun n => ∫ ω, cubes (Z n) (J n) ω ∂P n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := h.nonneg
  let δ := ε/(V+2)
  have hh : 0 < V+2 := by positivity
  have hd : 0 < δ := div_pos hε hh
  filter_upwards [h.centered,h.variance.eventually_lt_const (show V < V+1 by linarith),
    h.fourth.eventually_lt_const (sq_pos_of_pos hd)] with n hc hv hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (cubes_nn _ _))]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*δ by positivity)
  have he : δ*(V+2) = ε := div_mul_cancel₀ _ hh.ne'
  refine (cube_estimate hc (J n) δ).trans_lt ?_
  refine (add_lt_add (mul_lt_mul_of_pos_left hv (sq_pos_of_pos hd)) hq).trans ?_
  rw [← he]
  nlinarith [mul_pos (sq_pos_of_pos hd) hh]

theorem quadratic :
    Tendsto (fun n => ∫ ω, |squares (Z n) (J n) ω - V| ∂P n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.centered,h.indep,h.fourth.eventually_lt_const (sq_pos_of_pos (half_pos hε)),
    (Metric.tendsto_nhds.mp h.variance _ (half_pos hε))] with n hc hi hq hv
  rw [Real.dist_eq] at hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact (squares_estimate hc hi (half_pos hε) hq.le).trans_lt
    ((add_lt_add_right hv (ε/2)).trans_eq (add_halves ε))

end NonlinearEW.Ordered.IndependentArray
