import NonlinearEW.OrderedArray
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# A bounded Lipschitz criterion for varying probability spaces
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive.Normal (Centered v q v_nn q_nn)
open Real
variable {V δ ε d B : ℝ} {f : ℝ → ℝ}
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → ℕ → Ω n → ℝ} {J : ℕ → ℕ}
variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {X : (n : ℕ) → Ω n → ℝ} {Y : Ω' → ℝ}

structure UnitTest (f : ℝ → ℝ) (B : ℝ) : Prop where
  lip : LipschitzWith 1 f
  bound : ∀ x, |f x| ≤ B

namespace UnitTest
variable (h : UnitTest f B)
include h

lemma nn : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

lemma osc (x y) : |f x - f y| ≤ 2*B :=
  (abs_sub _ _).trans ((add_le_add (h.bound _) (h.bound _)).trans_eq (two_mul B).symm)

lemma int (hx : Measurable Y) : Integrable (fun ω => f (Y ω)) μ :=
  (integrable_const B).mono' (h.lip.continuous.measurable.comp hx).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (h.bound _))

lemma limit (hl : TendstoInDistribution X atTop Y P μ) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂μ)) :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hl.forall_aemeasurable
    hl.aemeasurable_limit).mp hl (BoundedContinuousFunction.mkOfBound
      ⟨f,h.lip.continuous⟩ (2*B) (fun x y => (Real.dist_eq _ _).le.trans (h.osc x y)))

end UnitTest

theorem distribution_of_tests (hx : ∀ n, AEMeasurable (X n) (P n))
    (hy : AEMeasurable Y μ)
    (ht : ∀ f B, UnitTest f B →
      Tendsto (fun n => ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ ω, f (Y ω) ∂μ))) :
    TendstoInDistribution X atTop Y P μ := by
  refine ⟨hx,hy,tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨B,hB⟩ ⟨L,hL⟩
  let c : ℝ := L + (1:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hf : UnitTest (fun x => f x / c) ((B+|f 0|)/c) := by
    constructor
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hc]
      rw [div_le_iff₀ hc,mul_comm _ c]
      have hl := hL.dist_le_mul x y
      simp only [Real.dist_eq] at hl
      exact hl.trans (by unfold c; nlinarith [abs_nonneg (x-y)])
    · intro x
      rw [abs_div,abs_of_pos hc]
      apply div_le_div_of_nonneg_right _ hc.le
      have hh := hB x 0
      rw [Real.dist_eq] at hh
      exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (f x) (f 0)).trans hh)
  have ht' := (ht _ _ hf).mul_const c
  simp only [integral_div,div_mul_cancel₀ _ hc.ne'] at ht'
  change Tendsto (fun n => ∫ z, f z ∂(P n).map (X n)) atTop (𝓝 (∫ z, f z ∂μ.map Y))
  rw [integral_map hy hL.continuous.aestronglyMeasurable]
  exact ht'.congr (fun n => (integral_map (hx n) hL.continuous.aestronglyMeasurable).symm)

open NonlinearEW.Positive.Normal (normalConstant normalConstant_pos target target_lip)
namespace IndependentArray
variable (h : IndependentArray P Z J V)
include h

theorem sum_law :
    TendstoInDistribution (fun n ω => ∑ j ∈ Finset.range (J n), Z n j ω)
      atTop (fun x : ℝ => √V*x) P (gaussianReal 0 1) := by
  refine distribution_of_tests (fun n =>
    (Finset.measurable_sum _ fun j _ => h.meas n j).aemeasurable)
    (by fun_prop) ?_
  intro f B hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/2)/normalConstant
  have hd : 0 < δ := div_pos (half_pos hε) normalConstant_pos
  have hs := ((h.variance.sqrt.sub_const (√V)).abs.mul_const (Stein.m 1))
  rw [sub_self,abs_zero,zero_mul] at hs
  filter_upwards [h.centered,h.indep,h.fourth.eventually_lt_const
    (show 0 < δ^4 by positivity), hs.eventually_lt_const (half_pos hε)] with n hc hi hq hs'
  rw [Real.dist_eq]
  refine (abs_sub_le _ (target (√(∑ j ∈ Finset.range (J n), v (P n) (Z n j))) f)
    (target (√V) f)).trans_lt ?_
  have hn := Positive.Normal.compare (Finset.range (J n)) hc hi hf.lip hd hq.le
  have ht := (target_lip hf.lip _ _).trans_lt hs'
  have he : normalConstant*δ = ε/2 := mul_div_cancel₀ _ normalConstant_pos.ne'
  exact (add_lt_add_of_le_of_lt (hn.trans_eq he) ht).trans_eq (add_halves ε)

def logLaw (V x : ℝ) := exp (√V*x - V/2)

theorem exp_law :
    TendstoInDistribution (fun n ω => exp ((∑ j ∈ Finset.range (J n), Z n j ω) - V/2))
      atTop (logLaw V) P (gaussianReal 0 1) :=
  h.sum_law.continuous_comp (g:=fun x => exp (x - V/2)) (by fun_prop)

end IndependentArray
end NonlinearEW.Ordered
