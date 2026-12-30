import NonlinearEW.SharpUpperSection
import NonlinearEW.SharpSecondVariance

/-!
# Stein estimate for the quadratic approximation with a finite lower cutoff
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

variable {F H : ℝ → ℝ}

def linearError (α β C : ℝ) :=
  firstError D C * (phiMass D * (2-α)) + mixedError D α β C * phiMass D

def quadraticError (α β C : ℝ) :=
  2*C*(testCost D 1 * cost α β (mid α) D.t) + 4*C*tangentCost D 1 * fluctScale α β

lemma first_part (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hlim : b ≤ Stein.cutoff α) (hc : cost α β (mid α) D.t ≤ 1/4) (h : Factors F H C) :
    |(∫ ω, J D α a b (N ω) * F (approx D α β a b (N ω)) ∂P) -
      (varCut D α b - varCut D α a) * (∫ ω, H (approx D α β a b (N ω)) ∂P)| ≤
      linearError D α β C := by
  have hn := h.nn
  have hq := q_square D hα h₂ ha hb
  have h₁ := q_mark_mid D hα h₂ ha.le hlim
  have h₀ := q_mark_one D hα h₂ ha.le le_rfl (by simpa using hlim)
  rw [mul_one] at h₀
  have hi₁ := h₁.1.const_mul (firstError D C)
  have hi₀ := h₀.1.const_mul (mixedError D α β C)
  rw [response_eq D hN hα h₂ ha hb h,← hq.2,← integral_mul_const,
    ← integral_sub (response_int D hα h₂ ha hb h β) (hq.1.mul_const _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (hi₁.add hi₀)
      (ae_of_all _ (section_bound D hN hα h₂ hβ ha hb hmax hlim hc h))).trans ?_)
  simp only [Pi.add_apply,integral_add hi₁ hi₀,integral_const_mul]
  unfold linearError
  refine add_le_add (mul_le_mul_of_nonneg_left h₁.2 ?_) (mul_le_mul_of_nonneg_left h₀.2 ?_)
  · unfold firstError
    positivity [B_nn D]
  · unfold mixedError
    positivity [B_nn D,testCost_nn D zero_le_one,contraction_nn D zero_le_one,
      cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le,fluctScale_pos hα h₂ hβ]

lemma second_part (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hlim : b ≤ Stein.cutoff α) (h : Factors F H C) :
    |∫ ω, R D α β a b (N ω) * F (approx D α β a b (N ω)) ∂P| ≤
      quadraticError D α β C := by
  have hr := R_power D hN hα h₂ hβ.le ha hb hmax le_rfl (by simpa using hlim)
  have h₁ := factors_self h (hα.trans (mid_left h₂)).le (mid_right h₂).le hr
    (fun ω => J D α a b (N ω))
  have h₂' := R_pair_bound D hN hα h₂ hβ ha hb le_rfl (by simpa using hlim)
    h.mf h.bf (by positivity [h.nn]) h.mixed
  unfold approx
  rw [product_shift (R_int D hN hα h₂ hβ.le ha hb) (R_meas D _ _ _ _)
    (J_meas D _ _ _) h.mf h.bf]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂')

omit [IsProbabilityMeasure P] in
lemma split_abs {u v w x y z : ℝ} (hx : |u-v| ≤ x) (hy : |w| ≤ y) (hz : |z| ≤ C) :
    |v + z - (u+w)| ≤ x + y + C := by
  rw [show v+z-(u+w) = (-(u-v) + -w) + z by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (by rw [abs_neg,abs_neg]; exact add_le_add hx hy)) hz)

def variance := D.data.o.asTest.variance

def steinError (α β : ℝ) :=
  linearError D α β (Stein.factor (variance D)) + quadraticError D α β (Stein.factor (variance D))

theorem approx_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ Stein.cutoff α) (hmax : Stein.cutoff α ≤ cutHeight β)
    (hc : cost α β (mid α) D.t ≤ 1/4) (hv : 0 < variance D)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    |(∫ ω, f (approx D α β a (Stein.cutoff α) (N ω)) ∂P) -
      ∫ x, f x ∂gaussianReal 0 (variance D)| ≤
      steinError D α β + Stein.factor (variance D) * varCut D α a := by
  let b := Stein.cutoff α
  let V := fun ω => approx D α β a b (N ω)
  let v := variance D
  obtain ⟨F,H,mf,mh,bf,bh,ht,he⟩ := Stein.solution hv hf
  have h : Factors F H (Stein.factor v) :=
    ⟨(Stein.factor_pos hv).le,mf,mh,bf,bh,ht⟩
  have hm : Measurable V := approx_meas D _ _ _ _
  have hi : Integrable V P := approx_int D hN hα h₂ hβ ha hb
  have hiH : Integrable (fun ω => H (V ω)) P := Stein.bounded_int hm mh bh
  have hiJ := product_int (J_int D hN hα h₂ ha hb) hm mf bf
  have hiR := product_int (R_int D hN hα h₂ hβ.le ha hb) hm mf bf
  have hvF : Integrable (fun ω => V ω * F (V ω)) P := product_int hi hm mf bf
  have h₁ := first_part D hN hα h₂ hβ ha hb hmax le_rfl hc h
  rw [varCut_full D hα h₂] at h₁
  have h₂' := second_part D hN hα h₂ hβ ha hb hmax le_rfl h
  have h₃ : |varCut D α a * (∫ ω, H (V ω) ∂P)| ≤ Stein.factor v * varCut D α a := by
    rw [abs_mul,abs_of_nonneg (varCut_nn D hα h₂ ha.le),mul_comm]
    refine mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans ?_)
      (varCut_nn D hα h₂ ha.le)
    exact (integral_mono hiH.abs (integrable_const _) (fun _ => bh _)).trans_eq (by simp [v])
  have hx : (∫ ω, f (V ω) ∂P) - ∫ x, f x ∂gaussianReal 0 v =
      (∫ ω, ((v:ℝ)*H (V ω)-V ω*F (V ω)) ∂P) := by
    unfold v
    simp_rw [← he]
    rw [integral_sub (Stein.lip_int hf hi) (integrable_const _)]
    simp
  have hy : (∫ ω, V ω * F (V ω) ∂P) =
      (∫ ω, J D α a b (N ω) * F (V ω) ∂P) +
        ∫ ω, R D α β a b (N ω) * F (V ω) ∂P := by
    rw [← integral_add hiJ hiR]
    exact integral_congr_ae (ae_of_all _ fun _ => add_mul _ _ _)
  change |(∫ ω, f (V ω) ∂P) - ∫ x, f x ∂gaussianReal 0 v| ≤ _
  rw [hx,integral_sub (hiH.const_mul _) hvF,integral_const_mul,hy,
    show (v:ℝ) * (∫ ω, H (V ω) ∂P) = ((v:ℝ) - varCut D α a) * (∫ ω, H (V ω) ∂P) +
      varCut D α a * (∫ ω, H (V ω) ∂P) by ring]
  exact split_abs h₁ h₂' h₃

end NonlinearEW.Sharp
