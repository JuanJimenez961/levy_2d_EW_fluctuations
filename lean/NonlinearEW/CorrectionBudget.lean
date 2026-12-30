import NonlinearEW.CorrectionMarks

/-! Integrable majorants with explicit dependence on the coupling and the index. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def Budget {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : X → ℝ) (B : ℝ) :=
  Integrable G μ ∧ (∫ x, G x ∂μ) ≤ B

namespace Budget
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G H : X → ℝ} {A B : ℝ}

lemma add (h₁ : Budget μ G A) (h₂ : Budget μ H B) :
    Budget μ (fun x => G x + H x) (A+B) :=
  ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1]; exact add_le_add h₁.2 h₂.2⟩

lemma mul (h : Budget μ G A) (hB : 0 ≤ B) :
    Budget μ (fun x => B * G x) (B * A) :=
  ⟨h.1.const_mul B, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 hB⟩

lemma flip [SFinite μ] {K : X × X → ℝ} (h : Budget (μ.prod μ) K A) :
    Budget (μ.prod μ) (fun x => K x.swap) A :=
  ⟨h.1.swap, by rw [integral_prod_swap]; exact h.2⟩

lemma abs_int (h : Budget μ G A) (h₀ : ∀ᵐ x ∂μ, |H x| ≤ G x) :
    |∫ x, H x ∂μ| ≤ A :=
  abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) h.1 h₀).trans h.2)

end Budget

def two (α : ℝ) := (intensity 2 α).prod (intensity 2 α)
abbrev wt (α a b : ℝ) (z : Z) := mark α a b z.2.2
abbrev probe (α a b : ℝ) (z : Z) := |q D α a b z|

lemma wt_meas (α a b : ℝ) : Measurable (wt α a b) :=
  (mark_meas α a b).comp measurable_snd.snd

variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)

include hα h₂ hβ ha hM hlim in
lemma mark_row (hL : Measurable (uncurry L))
    (hs : ∀ z, Side D α β a b z (L z)) (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hi : Budget (intensity 2 α) (fun z => f z * wt α a b z) C) :
    Budget (two α) (fun p => |L p.1 p.2| * wt α a b p.2 * f p.1)
      (linkBound D M * fluctScale α β * C) := by
  let X := fun p : Z × Z => |L p.1 p.2| * wt α a b p.2 * f p.1
  have hu : Measurable X :=
    (hL.norm.mul ((wt_meas α a b).comp measurable_snd)).mul (hf.comp measurable_fst)
  have hn' (z y : Z) : 0 ≤ X (z,y) := mul_nonneg
    (mul_nonneg (abs_nonneg _) (mark_nn hα h₂ ha.le b y.2.2)) (hn z)
  let R := linkBound D M * fluctScale α β
  have ht : 0 ≤ R := mul_nonneg (linkBound_nn D (zero_le_one.trans hM))
    (fluctScale_pos hα h₂ hβ).le
  have hr (z : Z) : Integrable (fun y => X (z,y)) (intensity 2 α) ∧
      (∫ y, X (z,y) ∂intensity 2 α) ≤ R * (f z * wt α a b z) := by
    have e := contract_mark D (hs z) hα h₂ hβ ha.le hM hlim
      (hL.comp (measurable_const.prodMk measurable_id))
    refine ⟨e.1.mul_const (f z),?_⟩
    dsimp only [X]
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right e.2 (hn z)).trans_eq (by unfold R wt; ring)
  have hi' := hi.mul ht
  have hm : Measurable (fun z => ∫ y, X (z,y) ∂intensity 2 α) :=
    (hu.stronglyMeasurable.integral_prod_right').measurable
  have hh (z) : 0 ≤ ∫ y, X (z,y) ∂intensity 2 α := integral_nonneg (hn' z)
  have hj := hi'.1.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (hh z)).trans_le (hr z).2)
  have hx : Integrable X (two α) := by
    refine (integrable_prod_iff hu.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => (hr z).1,?_⟩
    simpa only [fun z y => Real.norm_of_nonneg (hn' z y)] using hj
  refine ⟨hx,?_⟩
  exact (integral_prod X hx).trans_le ((integral_mono hj hi'.1 (fun z => (hr z).2)).trans hi'.2)

include hα h₂ ha hM hlim in
lemma two_marks :
    Budget (intensity 2 α) (fun z => probe D α a b z * wt α a b z * wt α a b z)
      (phiMass D * M^2 * (2-α)) := by
  have h := q_mark D (p:=2) hα h₂ ha.le (zero_le_one.trans hM) hlim (by norm_num) (by linarith)
  simp only [Real.rpow_two, sq, ← mul_assoc] at h
  have h₁ : (2-α)/(2+1-α) ≤ 2-α :=
    div_le_self (by linarith) (by linarith)
  have h₂' : M ^ (2+1-α) ≤ M ^ (2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  rw [Real.rpow_two] at h₂'
  refine ⟨h.1,h.2.trans ?_⟩
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (phiMass_nn D))
    h₂' (by positivity [zero_le_one.trans hM])
    (mul_nonneg (phiMass_nn D) (by linarith))).trans_eq ?_
  ring

end NonlinearEW.Sharp.Correction
