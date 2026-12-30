import NonlinearEW.SharpSecondRemainder
import NonlinearEW.SharpSecondMarks

/-!
# First nonlinear error, second term and cubic remainder in the midpoint norm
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

def testCost (M : ℝ) := 8 * M * (D.t * ((∫ x, ‖D.h x‖) * (1 + D.bound)))

lemma bound_nn : 0 ≤ D.bound := (norm_nonneg _).trans (D.bounded 0)

lemma testCost_nn (hM : 0 ≤ M) : 0 ≤ testCost D M := by
  unfold testCost
  have hi : 0 ≤ ∫ x, ‖D.h x‖ := integral_nonneg fun _ => norm_nonneg _
  positivity [D.ht,bound_nn D]

lemma last_power_core (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (ha : 0 < a) (hM : 1 ≤ M)
    (hw : (∫⁻ z, weight (noiseScale α) a b z ^ mid α ∂levyMeasure α) ≤ ENNReal.ofReal (2*M))
    {F : SpaceTime 2 → Env → ℝ} (hm : Measurable (uncurry F))
    (hi : First N P α (lastJump D α a b F))
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ r : SpaceTime 2, 0 ≤ r.1 → r.1 ≤ D.t →
      (∫⁻ ω, ‖F r (N ω)‖ₑ ^ mid α ∂P) ≤ ENNReal.ofReal B)
    {X : Ω → ℝ} (hx : Measurable X)
    (he : ∀ᵐ ω ∂P, X ω = compInt (lastJump D α a b F) (intensity 2 α) (N ω)) :
    Power P (mid α) X (testCost D M * B) := by
  have hp := hα.trans (mid_left h₂)
  have hp₂ := mid_right h₂
  refine Power.of_lintegral hx (zero_lt_one.trans hp).le
    (mul_nonneg (testCost_nn D (zero_le_one.trans hM)) hB) ?_
  rw [lintegral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => ‖x‖ₑ ^ mid α) h)]
  refine (compInt_uniform (meckeOn_of_satisfiesMecke hN univ)
    hi.meas hi.pred hi.finite hp hp₂).trans ?_
  rw [last_eq D hα h₂ ha.le]
  have h := tested_energy (α:=α) (measurable_weight (noiseScale α) a b) D.measurable D.integrable
    D.bounded hm hp.le hp₂.le ENNReal.ofReal_ne_top hf
  rw [← ofReal_integral_norm_eq_lintegral_eNorm D.integrable] at h
  refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' hw le_rfl))).trans_eq ?_
  have h₀ := zero_le_one.trans hM
  have h₁ : 0 ≤ ∫ x, ‖D.h x‖ := integral_nonneg fun _ => norm_nonneg _
  unfold testCost
  rw [show 8 * M = 4 * (2 * M) by ring]
  simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_mul D.ht.le,
    ENNReal.ofReal_mul h₁,ENNReal.ofReal_mul h₀,
    ENNReal.ofReal_mul (show 0 ≤ 1+D.bound by positivity [bound_nn D]),mul_assoc]
  norm_num

lemma last_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (ha : 0 < a) (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    {F : SpaceTime 2 → Env → ℝ} (hm : Measurable (uncurry F))
    (hi : First N P α (lastJump D α a b F))
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ r : SpaceTime 2, 0 ≤ r.1 → r.1 ≤ D.t →
      (∫⁻ ω, ‖F r (N ω)‖ₑ ^ mid α ∂P) ≤ ENNReal.ofReal B)
    {X : Ω → ℝ} (hx : Measurable X)
    (he : ∀ᵐ ω ∂P, X ω = compInt (lastJump D α a b F) (intensity 2 α) (N ω)) :
    Power P (mid α) X (testCost D M * B) :=
  last_power_core D hN hα h₂ ha hM (weight_mid hα h₂ ha.le hM hlim) hm hi hB hf hx he

lemma R_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) :
    Power P (mid α) (fun ω => R D α β a b (N ω))
      (testCost D M * cost α β (mid α) D.t) := by
  have hi := (K_pair D hα h₂ hβ ha hb).first hN
  rw [inner_eq] at hi
  refine last_power D hN hα h₂ ha hM hlim (prior_meas α β a b) hi
    (cost_nn hα hβ (mid_left h₂) (mid_right h₂) D.ht.le)
    (prior_power hN hα hβ ha hb hmax (mid_left h₂) (mid_right h₂))
    (R_meas D α β a b) ?_
  exact ae_of_all _ fun ω => by rw [R,double,inner_eq]

lemma tail_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hc : cost α β (mid α) D.t ≤ 1/4) :
    Power P (mid α) (fun ω => Y D N α β a b ω - J D α a b (N ω))
      (testCost D M * (cost α β (mid α) D.t * 4)) := by
  have hi := tail_first D hN hα h₂ hβ.le ha hb
  have he := tail_ae D hN hα h₂ hβ ha hb
  rw [tail_eq] at hi he
  have hn := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  refine last_power D hN hα h₂ ha hM hlim (F:=fun r n => pre α β a b r n - 1)
    ((pre_meas α β a b).sub_const 1) hi
    (by positivity) ?_ ((Y_meas D _ _ _ _).sub (J_meas D _ _ _)) he
  intro r hr ht
  rw [ENNReal.ofReal_mul hn,show ENNReal.ofReal 4 = 4 by norm_num]
  exact centered hN hα hβ.le ha hb hmax (mid_left h₂) (mid_right h₂) hc r hr ht

lemma tail_power_uniform (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ 2)
    (hc : cost α β (mid α) D.t ≤ 1/4) :
    Power P (mid α) (fun ω => Y D N α β a b ω - J D α a b (N ω))
      (testCost D 2 * (cost α β (mid α) D.t * 4)) := by
  have hi := tail_first D hN hα h₂ hβ.le ha hb
  have he := tail_ae D hN hα h₂ hβ ha hb
  rw [tail_eq] at hi he
  have hn := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  have hw : (∫⁻ z, weight (noiseScale α) a b z ^ mid α ∂levyMeasure α) ≤
      ENNReal.ofReal (2*2) := by
    refine (weight_bound hα h₂ ha.le (zero_le_one.trans hM) hlim
      (mid_left h₂)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (2-α)/(mid α-α)=2 by
      apply (div_eq_iff (sub_pos.mpr (mid_left h₂)).ne').mpr
      unfold mid
      ring]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hM
      (sub_le_sub_right (mid_right h₂).le α)).trans hsmall) (by norm_num)
  refine last_power_core D hN hα h₂ ha (by norm_num : (1:ℝ) ≤ 2) hw (F:=fun r n => pre α β a b r n - 1)
    ((pre_meas α β a b).sub_const 1) hi
    (by positivity) ?_ ((Y_meas D _ _ _ _).sub (J_meas D _ _ _)) he
  intro r hr ht
  rw [ENNReal.ofReal_mul hn,show ENNReal.ofReal 4 = 4 by norm_num]
  exact centered hN hα hβ.le ha hb hmax (mid_left h₂) (mid_right h₂) hc r hr ht

lemma cubic_power (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hc : cost α β (mid α) D.t ≤ 1/4) :
    Power P (mid α) (fun ω => Y D N α β a b ω - J D α a b (N ω) - R D α β a b (N ω))
      (testCost D M * (cost α β (mid α) D.t * (cost α β (mid α) D.t * 4))) := by
  have hi := (tail_first D hN hα h₂ hβ.le ha hb).sub ((K_pair D hα h₂ hβ.le ha hb).first hN)
  rw [cubic_eq] at hi
  have hn := cost_nn hα hβ.le (mid_left h₂) (mid_right h₂) D.ht.le
  refine last_power D hN hα h₂ ha hM hlim
    (F:=fun r n => pre α β a b r n - 1 - prior α β a b r n)
    (((pre_meas α β a b).sub_const 1).sub (prior_meas α β a b)) hi (by positivity) ?_
    (((Y_meas D _ _ _ _).sub (J_meas D _ _ _)).sub (R_meas D _ _ _ _))
    (cubic_ae D hN hα h₂ hβ ha hb)
  intro r hr ht
  rw [ENNReal.ofReal_mul hn,ENNReal.ofReal_mul hn,show ENNReal.ofReal 4 = 4 by norm_num]
  exact second_point hN hα hβ.le ha hb hmax (mid_left h₂) (mid_right h₂) hc r hr ht

end NonlinearEW.Sharp
