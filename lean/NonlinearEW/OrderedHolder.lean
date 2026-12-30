import NonlinearEW.OrderedSigned

/-!
# Estimates for fractional mixed products
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {F G : Ω → ℝ≥0∞} {p r : ℝ} {X Y B : ℝ≥0∞}

theorem mixed_holder (hp : 1 < p) (hf : Measurable F) (hg : Measurable G)
    (hF : (∫⁻ ω, F ω ^ p ∂P) ≤ B * X^p) (hG : (∫⁻ ω, G ω ^ p ∂P) ≤ B * Y^p) :
    (∫⁻ ω, F ω * G ω ^ (p-1) ∂P) ≤ B * X * Y ^ (p-1) := by
  have hp' : 0 < p := by linarith
  have hq : 0 < p-1 := by linarith
  have hqr : 0 < p / (p-1) := by positivity
  have hc : p.HolderConjugate (p/(p-1)) := by
    refine Real.holderConjugate_iff.mpr ⟨hp,?_⟩
    rw [inv_div]
    field_simp
    ring
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq P hc hf.aemeasurable
    (hg.pow_const (p-1)).aemeasurable
  simp only [Pi.mul_apply,← ENNReal.rpow_mul,show (p-1)*(p/(p-1)) = p by field_simp] at he
  have h₁ : 0 ≤ 1/p := by positivity
  have h₂ : 0 ≤ 1/(p/(p-1)) := by positivity
  refine (he.trans (mul_le_mul' (ENNReal.rpow_le_rpow hF h₁)
    (ENNReal.rpow_le_rpow hG h₂))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h₁, ENNReal.mul_rpow_of_nonneg _ _ h₂,
    mul_mul_mul_comm,← ENNReal.rpow_add_of_nonneg _ _ h₁ h₂,
    show 1 / p + 1 / (p / (p-1)) = 1 by simpa only [one_div] using hc.inv_add_inv_eq_one,
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,show p * (1/p) = 1 by field_simp,
    show p * (1/(p/(p-1))) = p-1 by field_simp,ENNReal.rpow_one,ENNReal.rpow_one,mul_assoc]

theorem sum_rpow_subadditive {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hr : 0 < r) (hr' : r ≤ 1) (U : Finset ι) :
    (∑ i ∈ U, f i) ^ r ≤ ∑ i ∈ U, f i ^ r := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr.ne']
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (Finset.sum_nonneg fun i _ => hf i) hr.le hr').trans
      (add_le_add_right ih _)

end NonlinearEW.Ordered
