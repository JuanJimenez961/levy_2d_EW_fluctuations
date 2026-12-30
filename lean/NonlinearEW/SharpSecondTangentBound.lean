import NonlinearEW.SharpSecondContraction

/-!
# A uniform bound on the response to a second difference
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

def tangentCost (M : ℝ) := contraction D M * (phiMass D * M)

lemma tangentCost_nn (hM : 0 ≤ M) : 0 ≤ tangentCost D M :=
  mul_nonneg (contraction_nn D hM) (mul_nonneg (phiMass_nn D) hM)

lemma two_link_scaled (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ T) (hC : 0 ≤ C)
    (V : Z → Z → ℝ) (hv : ∀ z y, 0 < y.1 → |V z y| ≤ C * |q D α a b z| * |q D α a b y|) :
    |∫ z, ∫ y, K D α β a b z y * V z y ∂intensity 2 α ∂intensity 2 α| ≤
      C * tangentCost D T * fluctScale α β := by
  have hs := fluctScale_pos hα h₂ hβ
  have ht := contraction_nn D ((Real.rpow_nonneg (zero_le_one.trans hM) (2-α)).trans hsmall)
  have h := q_mark_one_scaled D hα h₂ ha hM hlim hsmall
  let c := C * (contraction D T * fluctScale α β)
  have hc : 0 ≤ c := by unfold c; positivity
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (h.1.const_mul c) ?_).trans ?_)
  · filter_upwards with z
    have hm : Measurable (K D α β a b z) :=
      (K_meas D α β a b).comp (measurable_const.prodMk measurable_id)
    have hr := (row_side D hα h₂ ha β b z).contract_scaled hα h₂ hβ ha hM hlim hsmall hm
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hr.1.const_mul (C * |q D α a b z|)) ?_).trans ?_)
    · filter_upwards with y
      rw [abs_mul,mul_left_comm (C * |q D α a b z|)]
      by_cases hy : 0 < y.1
      · exact mul_le_mul_of_nonneg_left (hv z y hy) (abs_nonneg _)
      · simp [K,link,hy]
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ C * |q D α a b z|)).trans_eq ?_
      unfold c
      ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2 hc).trans_eq ?_
    unfold c tangentCost
    ring

lemma two_link_bound (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hC : 0 ≤ C)
    (V : Z → Z → ℝ) (hv : ∀ z y, 0 < y.1 → |V z y| ≤ C * |q D α a b z| * |q D α a b y|) :
    |∫ z, ∫ y, K D α β a b z y * V z y ∂intensity 2 α ∂intensity 2 α| ≤
      C * tangentCost D M * fluctScale α β :=
  two_link_scaled D hα h₂ hβ ha hM hlim (small_ceiling hα hM) hC V hv

lemma pre_nn (α β a b : ℝ) (r : SpaceTime 2) (n : Env) : 0 ≤ pre α β a b r n :=
  ENNReal.toReal_nonneg

lemma pre_delta_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) {r : SpaceTime 2} (hr : 0 ≤ r.1)
    {G : Ω → ℝ} (h : ∀ ω, |G ω| ≤ C) :
    |∫ ω, pre α β a b r (N ω) * G ω ∂P| ≤ C := by
  have hi := pre_int_mean hN hα hβ ha hb r hr
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.1.mul_const C) ?_).trans_eq ?_)
  · filter_upwards with ω
    rw [abs_mul,abs_of_nonneg (pre_nn _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (h ω) (pre_nn _ _ _ _ _ _)
  · rw [integral_mul_const,hi.2,one_mul]

variable {F : ℝ → ℝ} {B : ℝ}

/-- In particular the tangent of a convex test in the lower bound is
bounded by a constant times the fluctuation scale. -/
theorem tangent_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) (hC : 0 ≤ C)
    (hd : ∀ u v x, |delta F u v x| ≤ C * |u| * |v|) :
    |∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * F (J D α a b (N ω)) ∂P| ≤
      C * tangentCost D M * fluctScale α β := by
  rw [tangent D hN hα h₂ hβ ha hb hF hB]
  apply two_link_bound D hα h₂ hβ ha.le hM hlim hC
  exact fun _ _ hy => pre_delta_bound hN hα hβ.le ha hb hy.le fun _ => hd _ _ _

theorem tangent_uniform (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α) (hsmall : M^(2-α) ≤ 2)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) (hC : 0 ≤ C)
    (hd : ∀ u v x, |delta F u v x| ≤ C * |u| * |v|) :
    |∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * F (J D α a b (N ω)) ∂P| ≤
      C * tangentCost D 2 * fluctScale α β := by
  rw [tangent D hN hα h₂ hβ ha hb hF hB]
  apply two_link_scaled D hα h₂ hβ ha.le hM hlim hsmall hC
  exact fun _ _ hy => pre_delta_bound hN hα hβ.le ha hb hy.le fun _ => hd _ _ _

theorem R_pair_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ B) (hC : 0 ≤ C)
    (hd : ∀ u v x, |delta F u v x| ≤ C * |u| * |v|) :
    |∫ ω, R D α β a b (N ω) * F (J D α a b (N ω)) ∂P| ≤
      C * tangentCost D M * fluctScale α β := by
  unfold R J
  rw [(K_pair D hα h₂ hβ.le ha hb).dual hN (q_meas D _ _ _) (q_int D hα h₂ ha hb) hF hB]
  apply two_link_bound D hα h₂ hβ ha.le hM hlim hC
  intro z y _
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono_of_nonneg
    (ae_of_all P fun ω => abs_nonneg
      (delta F (q D α a b z) (q D α a b y) (J D α a b (N ω))))
    (integrable_const (C * |q D α a b z| * |q D α a b y|)) (ae_of_all _ fun _ => hd _ _ _)
  simpa only [integral_const,probReal_univ,one_smul,J] using h

end NonlinearEW.Sharp
