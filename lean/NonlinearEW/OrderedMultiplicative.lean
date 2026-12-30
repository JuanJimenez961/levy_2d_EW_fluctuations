import NonlinearEW.OrderedTaylor

/-!
# The multiplicative limit theorem

Independent centered rows with variance sums tending to `V` and
vanishing sums of fourth moments give the mean-one lognormal law
with log variance `V`. The proof allows varying sample spaces and
does not assume positivity of the individual factors.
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

lemma rowExp_meas (hm : ∀ j, Measurable (Z j)) (J : ℕ) (V : ℝ) :
    Measurable (rowExp Z J V) := by
  unfold rowExp
  exact ((Finset.measurable_sum _ fun j _ => hm j).sub_const _).exp

theorem expected_taylor (hc : ∀ j, Centered P (Z j)) (hi : iIndepFun Z P)
    (hf : UnitTest f B) (hd : 0 < δ) (hd' : δ ≤ 1) (J : ℕ) (V : ℝ) :
    |(∫ ω, f (productOf Z J ω) ∂P) - (∫ ω, f (rowExp Z J V ω) ∂P)| ≤
      2*δ*(1+v P (productOf Z J)) +
        2*B * (8*(∫ ω, cubes Z J ω ∂P) +
          (2*(∫ ω, cubes Z J ω ∂P) + ∫ ω, |squares Z J ω - V| ∂P)/δ) := by
  have hm (j) := (hc j).meas
  have h₁ : Measurable (productOf Z J) :=
    Finset.measurable_prod _ (fun j _ => measurable_const.add (hm j))
  have h₂ := rowExp_meas hm J V
  have hp := (indep_product hc hi J).1.integrable_sq
  have hx := cubes_int hc J
  have hy := ((squares_int hc J).sub (integrable_const V)).abs
  have h₃ := (integrable_const (1:ℝ) (μ:=P)).fun_add hp
  have h₄ := (hx.const_mul (2:ℝ)).fun_add hy
  have h₅ := (hx.const_mul (8:ℝ)).fun_add (h₄.div_const δ)
  rw [← integral_sub (hf.int h₁) (hf.int h₂)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono ((hf.int h₁).sub (hf.int h₂)).abs
    ((h₃.const_mul (2*δ)).fun_add (h₅.const_mul (2*B))) (test_taylor hf hd hd' Z J V)).trans_eq ?_
  rw [integral_add (h₃.const_mul _) (h₅.const_mul _),integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) hp,integral_const,probReal_univ,one_smul,
    integral_add (hx.const_mul _) (h₄.div_const _),integral_const_mul,integral_div,
    integral_add (hx.const_mul _) hy,integral_const_mul]
  rfl

end NonlinearEW.Ordered
namespace NonlinearEW.Ordered.IndependentArray
open Real
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → ℝ} {J : ℕ → ℕ} {V B : ℝ} {f : ℝ → ℝ}
    (h : IndependentArray P Z J V)
include h

theorem tests (hf : UnitTest f B) :
    Tendsto (fun n => ∫ ω, f (productOf (Z n) (J n) ω) ∂P n) atTop
      (𝓝 (∫ x, f (logLaw V x) ∂gaussianReal 0 1)) := by
  have he := hf.limit h.exp_law
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < 4*(1+exp V) := by positivity
  let δ := min 1 ((ε/2)/(4*(1+exp V)))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hp)
  have hd' : δ ≤ 1 := min_le_left _ _
  have ha : 2*δ*(1+exp V) < ε/2 := by
    have hh := (le_div_iff₀ hp).mp (show δ ≤ _ from min_le_right _ _)
    linarith
  have ht := ((h.product_limit.const_add 1).const_mul (2*δ)).add
    (((h.cubic.const_mul 8).add (((h.cubic.const_mul 2).add h.quadratic).div_const δ)).const_mul
      (2*B))
  simp only [mul_zero,add_zero,zero_div] at ht
  filter_upwards [h.centered,h.indep,ht.eventually_lt_const ha,
    Metric.tendsto_nhds.mp he _ (half_pos hε)] with n hc hi ht' he'
  rw [Real.dist_eq] at he' ⊢
  refine (abs_sub_le _ (∫ ω, f (rowExp (Z n) (J n) V ω) ∂P n) _).trans_lt ?_
  exact (add_lt_add ((expected_taylor hc hi hf hd hd' _ _).trans_lt ht') he').trans_eq
    (add_halves ε)

theorem lognormal :
    TendstoInDistribution (fun n => productOf (Z n) (J n)) atTop (logLaw V)
      P (gaussianReal 0 1) :=
  distribution_of_tests (fun n => (h.product_meas n).aemeasurable)
    (by unfold logLaw; fun_prop) (fun _ _ => h.tests)

end NonlinearEW.Ordered.IndependentArray
