import NonlinearEW.SharpSecondUnbounded
import NonlinearEW.SharpSecondRemainder

/-!
# Integrable products between the PAM and a fourth-moment witness
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp
open NonlinearEW.White
open NonlinearEW.White.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p T C M : ℝ}
  (D : Flat.Probe)

private lemma product_le (x y : ℝ) (hp : 3/2 ≤ p) :
    |x| * |y| ≤ |x| + |x| ^ p + |y| ^ (4:ℕ) := by
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hx' := Real.rpow_nonneg hx p
  have hy' : 0 ≤ |y|^(4:ℕ) := by positivity
  rcases le_total |y| 1 with h|h
  · nlinarith
  rcases le_total |x| (|y|^2) with h₁|h₁
  · have hh := mul_le_mul_of_nonneg_right h₁ hy
    have h₂ := mul_le_mul_of_nonneg_right h (pow_nonneg hy 3)
    linarith
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hx ?_) hy'
    have hx₁ : 1 ≤ |x| := by nlinarith
    apply le_of_sq_le_sq _ hx'
    rw [mul_pow,← Real.rpow_mul_natCast hx]
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    have h₂ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show ((3:ℕ):ℝ) ≤ p * ((2:ℕ):ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast,pow_succ] at h₂
    exact h₂

lemma integrable_product {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Integrable f μ) (hg : Measurable g) (hp : 3/2 ≤ p)
    (h₁ : (∫⁻ x, ‖f x‖ₑ^p ∂μ) ≠ ∞) (h₂ : (∫⁻ x, ‖g x‖ₑ^(4:ℕ) ∂μ) ≠ ∞) :
    Integrable (fun x => f x * g x) μ := by
  have hp₀ : 0 ≤ p := by linarith
  have hx : Integrable (fun x => |f x|^p) μ := by
    refine ⟨(hf.aemeasurable.norm.pow_const p).aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖|f x|^p‖ₑ ∂μ) < ∞
    simp only [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀] at h₁
    simpa only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] using h₁.lt_top
  have hy : Integrable (fun x => |g x|^(4:ℕ)) μ := by
    refine ⟨(hg.norm.pow_const _).aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖|g x|^(4:ℕ)‖ₑ ∂μ) < ∞
    simpa only [eNorm_pow,Real.eNorm_eq_ofReal_abs,abs_abs] using h₂.lt_top
  refine ((hf.abs.add hx).add hy).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact product_le _ _ hp

lemma pre_difference_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hp : α < p) (hp₂ : p < 2) (r : SpaceTime 2) (hr : 0 ≤ r.1) (ht : r.1 ≤ T) :
    (∫⁻ ω, ‖pre α β a b r (N ω) - 1‖ₑ^p ∂P) ≤
      2 * (ENNReal.ofReal (2 * Real.exp (Cutoff.rate α β b p * T)) + 1) := by
  have hm' := (pre_meas α β a b).comp
    (show Measurable fun ω : Ω => (r,N ω) from measurable_const.prodMk N.measurable)
  have hm : Measurable fun ω => pre α β a b r (N ω) := hm'
  simp_rw [sub_eq_add_neg (pre _ _ _ _ _ _)]
  refine (lintegral_mono fun ω => sub_power_bound _ _ (hα.trans hp).le hp₂.le).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,lintegral_add_left (hm.eNorm.pow_const p)]
  simp only [eNorm_neg,eNorm_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one]
  exact mul_le_mul' le_rfl (add_le_add (pre_moment hN hα hβ ha hb hp hp₂ r hr ht) le_rfl)

lemma tail_energy (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hp : α < p) (hp₂ : p < 2) :
    (∫⁻ ω, ∫⁻ z, ‖tailJump D α β a b z (N ω)‖ₑ ^ p ∂intensity 2 α ∂P) ≠ ∞ := by
  let F := fun r n => pre α β a b r n - 1
  have hm : Measurable (uncurry F) := (pre_meas α β a b).sub_const 1
  have h := tested_energy (α:=α) (measurable_weight (noiseScale α) a b) D.measurable
    D.integrable D.bounded hm (hα.trans hp).le hp₂.le (by finiteness)
    (pre_difference_bound hN hα hβ ha hb hp hp₂ (T:=D.t))
  rw [tail_eq,last_eq D hα h₂ ha.le]
  have hw := lintegral_weight_rpow_le (b:=b) (zero_lt_one.trans hα).le
    (noiseScale_pos hα h₂).le ha.le hp
  have hi := D.integrable.hasFiniteIntegral.ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) (by finiteness)) h


/-- Duality of the nonlinear part against any observable and insertion
with finite fourth moments. Every positive lower cutoff is allowed. -/
theorem tail_shift (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    {H : Env → ℝ} {V : Z → Ω → ℝ}
    (hm : Measurable fun ω => H (N ω))
    (hm' : Measurable fun v : Z × Ω => H (N v.2 + Measure.dirac v.1))
    (hv : Measurable (uncurry V))
    (he : ∀ᵐ z ∂intensity 2 α, ∀ᵐ ω ∂P, H (N ω + Measure.dirac z) - H (N ω) = V z ω)
    (hH₄ : (∫⁻ ω, ‖H (N ω)‖ₑ ^ (4:ℕ) ∂P) ≠ ∞)
    (hV₄ : (∫⁻ z, ∫⁻ ω, ‖V z ω‖ₑ ^ (4:ℕ) ∂P ∂intensity 2 α) ≠ ∞) :
    Integrable (fun ω => (Y D N α β a b ω - J D α a b (N ω)) * H (N ω)) P ∧
    (∀ᵐ z ∂intensity 2 α, Integrable (fun ω => tailJump D α β a b z (N ω) * V z ω) P) ∧
    (∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * H (N ω) ∂P) =
      ∫ z, ∫ ω, tailJump D α β a b z (N ω) * V z ω ∂P ∂intensity 2 α := by
  have hi := tail_first D hN hα h₂ hβ.le ha hb
  have hpow := tail_energy D hN hα h₂ hβ.le ha hb (mid_left h₂) (mid_right h₂)
  have hp : 3/2 ≤ mid α := by unfold mid; linarith
  have hh := compInt_uniform (meckeOn_of_satisfiesMecke hN univ)
    hi.meas hi.pred hi.finite (hα.trans (mid_left h₂)) (mid_right h₂)
  have hprod := integrable_product (hi.integrable hN) hm hp
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hpow) hh) hH₄
  have hvprod := integrable_product hi.joint hv hp
    (by rw [lintegral_prod_symm _ ((measurable_comp_kernel hi.meas).eNorm.pow_const
      (mid α)).aemeasurable]; exact hpow)
    (by rw [lintegral_prod _ (hv.eNorm.pow_const (4:ℕ)).aemeasurable]; exact hV₄)
  have hprod' := (tail_ae D hN hα h₂ hβ ha hb).mono fun ω h => congrArg (· * H (N ω)) h
  exact ⟨hprod.congr (hprod'.mono fun _ h => h.symm),hvprod.prod_right_ae,
    (integral_congr_ae hprod').trans (hi.shift hN hm hm' hv he hprod hvprod)⟩

end NonlinearEW.Sharp
