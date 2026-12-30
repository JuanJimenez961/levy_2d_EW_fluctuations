import NonlinearEW.SharpUpperJump

/-!
# Control of the add-one term in the Stein equation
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

def response (N : Kernel Ω Z) (P : Measure Ω) (α β a b : ℝ) (F : ℝ → ℝ) (z : Z) :=
  q D α a b z * ∫ ω, (F (approx D α β a b (N ω + Measure.dirac z)) -
    F (approx D α β a b (N ω))) ∂P

lemma response_int (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hb : a ≤ b)
    (h : Factors F H C) (β : ℝ) :
    Integrable (response D N P α β a b F) (intensity 2 α) := by
  have h₁ := inserted_meas (N:=N) (X:=approx D α β a b) fun _ _ => approx_meas D _ _ _ _
  have h₂' := approx_meas D (N:=N) α β a b
  have hm : Measurable (response D N P α β a b F) :=
    (q_meas D α a b).mul (((h.mf.comp h₁).sub (h.mf.comp
      (h₂'.comp measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  refine ((q_int D hα h₂ ha hb).abs.mul_const (C+C)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [response,Real.norm_eq_abs,abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const (C+C))
    (ae_of_all _ fun _ => (abs_sub _ _).trans (add_le_add (h.bf _) (h.bf _)))).trans_eq ?_
  simp

lemma response_eq (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (ha : 0 < a) (hb : a ≤ b) (h : Factors F H C) (β : ℝ) :
    (∫ ω, J D α a b (N ω) * F (approx D α β a b (N ω)) ∂P) =
      ∫ z, response D N P α β a b F z ∂intensity 2 α := by
  have hi := First.const (N:=N) (P:=P) (q_meas D α a b) (q_int D hα h₂ ha hb)
  have h₁ := inserted_meas (N:=N) (X:=approx D α β a b) fun _ _ => approx_meas D _ _ _ _
  have h₂' := approx_meas D (N:=N) α β a b
  have he := compInt_mul_observable hN hi.meas hi.pred hi.finite
    (fun n => F (approx D α β a b n)) (h.mf.comp h₂') (h.mf.comp h₁) (fun _ => h.bf _)
  simpa only [response,integral_const_mul,J,single] using he

def firstError (C : ℝ) := 12 * C * B D

def mixedError (α β C : ℝ) :=
  2*C*(testCost D 1 + 4*B D) * cost α β (mid α) D.t +
  4*C*contraction D 1 * fluctScale α β

lemma section_bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b) (hmax : b ≤ cutHeight β)
    (hlim : b ≤ Stein.cutoff α) (hc : cost α β (mid α) D.t ≤ 1/4)
    (h : Factors F H C) (z : Z) :
    |response D N P α β a b F z -
      q D α a b z ^ 2 * (∫ ω, H (approx D α β a b (N ω)) ∂P)| ≤
      firstError D C * (|q D α a b z| * mark α a b z.2.2 ^ mid α) +
      mixedError D α β C * (|q D α a b z| * mark α a b z.2.2) := by
  by_cases hm : 0 < mark α a b z.2.2
  · have hp := mid_left h₂
    have hp₂ := mid_right h₂
    have hh := exchange h (hα.trans hp).le hp₂.le
      (R_meas D _ _ _ _) (jump_meas D _ _ _ _ z) (J_meas D _ _ _)
      (jump_int D hN hα h₂ hβ ha hb z)
      (R_power D hN hα h₂ hβ.le ha hb hmax le_rfl (by simpa using hlim))
      (jump_power D hN hα h₂ hβ ha hb hmax hp hp₂ z) hm
      (shift_power D hN hα h₂ hβ ha hb hmax hp hp₂ hc z)
      (jump_pair D hN hα h₂ hβ ha hb hlim h z)
    have he := integral_congr_ae ((approx_insert D hN hα h₂ hβ ha hb z).mono fun ω h =>
      congrArg (fun x => F x - F (approx D α β a b (N ω))) h)
    rw [response,he,sq,mul_assoc,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq ?_
    unfold firstError mixedError
    ring
  · have hz : mark α a b z.2.2 = 0 := le_antisymm (le_of_not_gt hm) (mark_nn hα h₂ ha.le b _)
    simp [response,q,Stein.product,hz]

end NonlinearEW.Sharp
