import NonlinearEW.SharpSecondDuhamel
import NonlinearEW.SharpSecondDual

/-!
# Two compensated insertions in the tangent of the tested nonlinear observable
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

/-- The entire nonlinear part, with no expansion in the number of earlier jumps. -/
def tailJump (α β a b : ℝ) (z : Z) (n : Env) :=
  lastJump D α a b (pre α β a b) z n - q D α a b z

lemma tail_first (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) : First N P α (tailJump D α β a b) :=
  (pre_first D hN hα h₂ hβ ha hb).sub (First.const (q_meas D α a b) (q_int D hα h₂ ha hb))

lemma tail_ae (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) :
    ∀ᵐ ω ∂P, Y D N α β a b ω - J D α a b (N ω) =
      compInt (tailJump D α β a b) (intensity 2 α) (N ω) := by
  have h := (pre_first D hN hα h₂ hβ.le ha hb).sub_ae
    (First.const (q_meas D α a b) (q_int D hα h₂ ha hb)) hN
  filter_upwards [duhamel D hN hα h₂ hβ ha hb,h] with ω hω hω'
  rw [hω]
  exact hω'.symm

lemma field_first (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (r : SpaceTime 2) :
    First N P α (fieldLink (weight β a b) 0 r (pre α β a b)) :=
  ⟨measurable_fieldLink (measurable_weight _ _ _) _ _ (pre_meas _ _ _ _),
    isPredictableFun_fieldLink _ _ _ (pre_pred _ _ _ _),
    lintegral_fieldLink_profile_ne_top hN (measurable_weight _ _ _) flat.heatFlow
      (mass_nonneg hα hβ ha hb) (lintegral_weight hα hβ ha hb) r ENNReal.one_ne_top⟩

lemma field_ae (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) {r : SpaceTime 2} (hr : 0 ≤ r.1) :
    ∀ᵐ ω ∂P, pre α β a b r (N ω) - 1 =
      compInt (fieldLink (weight β a b) 0 r (pre α β a b)) (intensity 2 α) (N ω) := by
  have h := ae_compInt_profile hN (measurable_weight _ _ _) flat.heatFlow
    (mass_nonneg hα hβ ha hb) (lintegral_weight hα hβ ha hb) r hr ENNReal.one_ne_top
  rw [show (flat.val r).toReal = 1 from ENNReal.toReal_one] at h
  filter_upwards [h,pre_ae hN β a b] with ω hω hω'
  rw [hω']
  exact hω.symm

lemma tail_slice (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b) (z : Z) :
    ∀ᵐ ω ∂P, tailJump D α β a b z (N ω) = q D α a b z *
      compInt (fieldLink (weight β a b) 0 (z.1,z.2.1) (pre α β a b)) (intensity 2 α) (N ω) := by
  by_cases hz : 0 ≤ z.1
  · filter_upwards [field_ae hN hα hβ ha hb (r:=(z.1,z.2.1)) hz] with ω hω
    rw [← hω,tailJump,lastJump,mul_sub,mul_one]
  · have hq : q D α a b z = 0 := by
      simp [q,Stein.product,Flat.Probe.phi,not_lt.mpr (lt_of_not_ge hz).le]
    simp [tailJump,lastJump,hq]

/-- The two finite differences, in the same order as the kernel. -/
def delta (F : ℝ → ℝ) (u v x : ℝ) := (F (x+v+u) - F (x+v)) - (F (x+u) - F x)

variable {F : ℝ → ℝ}

lemma delta_bound (hB : ∀ x, |F x| ≤ C) (u x : ℝ) : |F (x+u) - F x| ≤ C+C :=
  (abs_sub _ _).trans (add_le_add (hB _) (hB _))

private lemma tangent_slice (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 ≤ β) (ha : 0 < a) (hb : a ≤ b)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) (z : Z) :
    (∫ ω, tailJump D α β a b z (N ω) *
        (F (J D α a b (N ω) + q D α a b z) - F (J D α a b (N ω))) ∂P) =
      ∫ y, K D α β a b z y * ∫ ω, pre α β a b (y.1,y.2.1) (N ω) *
        delta F (q D α a b z) (q D α a b y) (J D α a b (N ω)) ∂P ∂intensity 2 α := by
  let H := fun x => F (x + q D α a b z) - F x
  have hm : Measurable H := (hF.comp (measurable_id.add_const _)).sub hF
  have h := (field_first hN hα hβ ha hb (z.1,z.2.1)).dual hN (q_meas D α a b)
    (q_int D hα h₂ ha hb) hm (delta_bound hB _)
  have he := integral_congr_ae ((tail_slice D hN hα hβ ha hb z).mono
    (fun ω h => congrArg (· * H (J D α a b (N ω))) h))
  simp only [mul_assoc,integral_const_mul] at he
  refine he.trans ?_
  unfold J
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [K,fieldLink,delta,H,mul_assoc,integral_const_mul]

/-- Exact tangent identity for a bounded observable of the linear convolution.
Only positivity and the first moment of the PAM enter, even for very large bands. -/
theorem tangent (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
    (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hF : Measurable F) (hB : ∀ x, |F x| ≤ C) :
    (∫ ω, (Y D N α β a b ω - J D α a b (N ω)) * F (J D α a b (N ω)) ∂P) =
      ∫ z, ∫ y, K D α β a b z y * ∫ ω, pre α β a b (y.1,y.2.1) (N ω) *
        delta F (q D α a b z) (q D α a b y) (J D α a b (N ω)) ∂P
          ∂intensity 2 α ∂intensity 2 α := by
  have he := integral_congr_ae ((tail_ae D hN hα h₂ hβ ha hb).mono
    (fun ω h => congrArg (· * F (J D α a b (N ω))) h))
  exact he.trans (((tail_first D hN hα h₂ hβ.le ha hb).dual hN (q_meas D α a b)
    (q_int D hα h₂ ha hb) hF hB).trans
      (integral_congr_ae (ae_of_all _ (tangent_slice D hN hα h₂ hβ.le ha hb hF hB))))

end NonlinearEW.Sharp
