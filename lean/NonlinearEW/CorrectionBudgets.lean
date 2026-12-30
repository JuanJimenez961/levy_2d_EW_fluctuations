import NonlinearEW.CorrectionBudget

/-! The two orientations use the same constants. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def weight0 (L : Z → Z → ℝ) (α a b : ℝ) (v : Z × Z) :=
  |L v.1 v.2| * wt α a b v.2 * probe D α a b v.1 +
  |L v.1 v.2| * wt α a b v.1 * probe D α a b v.2

def weight1 (L : Z → Z → ℝ) (α a b : ℝ) (v : Z × Z) :=
  |L v.1 v.2| * wt α a b v.2 * (probe D α a b v.1 * wt α a b v.1) +
  |L v.1 v.2| * wt α a b v.1 * (probe D α a b v.2 * wt α a b v.2)

def b₀ (M : ℝ) := 2*linkBound D M*(phiMass D*M)
def b₁ (M : ℝ) := 2*linkBound D M*(phiMass D*M^2)

variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
lemma flipmeas {K : Z → Z → ℝ} (h : Measurable (uncurry K)) :
    Measurable (uncurry (fun z y => K y z)) := h.comp measurable_swap

set_option maxHeartbeats 300000 in
include hα h₂ hβ ha hb hM hlim in
lemma budgets (δ : ℝ) :
    Budget (two α) (weight0 D (kept D α β a b δ) α a b)
      (b₀ D M * fluctScale α β) ∧
    Budget (two α) (weight1 D (kept D α β a b δ) α a b)
      (b₁ D M * fluctScale α β * (2-α)) := by
  have hl := (kept_pair D hα h₂ hβ ha hb δ).meas
  have hl' := flipmeas hl
  have hq : Measurable (probe D α a b) := (q_meas D α a b).norm
  have hn : ∀ z, 0 ≤ probe D α a b z := fun _ => abs_nonneg _
  have hq' := hq.mul (wt_meas α a b)
  have hn' z := mul_nonneg (hn z) (mark_nn hα h₂ ha.le b z.2.2)
  have h₀ : Budget (intensity 2 α) (fun z => probe D α a b z * wt α a b z)
      (phiMass D * M) := q_mark_one D hα h₂ ha.le hM hlim
  have h₁ := two_marks D hα h₂ ha hM hlim
  have hrow := fun z => (sides D hα h₂ hβ ha b δ z).1
  have hcol := fun z => (sides D hα h₂ hβ ha b δ z).2
  have hp := mark_row D hα h₂ hβ ha hM hlim hl hrow hq hn h₀
  have hp' := mark_row D hα h₂ hβ ha hM hlim hl' hcol hq hn h₀
  have ht := mark_row D hα h₂ hβ ha hM hlim hl hrow hq' hn' h₁
  have ht' := mark_row D hα h₂ hβ ha hM hlim hl' hcol hq' hn' h₁
  constructor
  · rw [show b₀ D M * fluctScale α β =
        linkBound D M * fluctScale α β * (phiMass D * M) +
        linkBound D M * fluctScale α β * (phiMass D * M) by unfold b₀; ring]
    exact hp.add (Budget.flip (μ:=intensity 2 α) hp')
  · rw [show b₁ D M * fluctScale α β * (2-α) =
        linkBound D M * fluctScale α β * (phiMass D * M^2 * (2-α)) +
        linkBound D M * fluctScale α β * (phiMass D * M^2 * (2-α)) by unfold b₁; ring]
    exact ht.add (Budget.flip (μ:=intensity 2 α) ht')

lemma weight0_nn (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a)
    (L : Z → Z → ℝ) (b : ℝ) (v : Z × Z) :
    0 ≤ weight0 D L α a b v := by
  unfold weight0 wt probe
  positivity [mark_nn hα h₂ ha.le b v.1.2.2,mark_nn hα h₂ ha.le b v.2.2.2]

end NonlinearEW.Sharp.Correction
