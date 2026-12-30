import NonlinearEW.CorrectionBudgets

/-! The first mixed moment, uniformly as the lower cutoff is removed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

variable {d e : ℝ → ℝ}

lemma rect_pair {J : Ω → ℝ} (h : Smooth F d e C) (hj : Measurable J)
    {A p q x y : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hp : |p| ≤ A*x) (hq : |q| ≤ A*y) (k : ℝ) :
    |k * ∫ ω, delta F p q (J ω) ∂P| ≤
      (|∫ ω, e (J ω) ∂P| * A) * (|k| * y * |p| + |k| * x * |q|) +
      C*A^2 * (|k| * y * (|p| * x) + |k| * x * (|q| * y)) := by
  have h₁ := rect_average (P:=P) h hj p q
  let Z₀ := |∫ ω, e (J ω) ∂P|
  have hz : 0 ≤ Z₀ := abs_nonneg _
  have hc := h.nn
  have h₂ : Z₀ * |p| * |q| ≤ Z₀*A*(y* |p|+x* |q|) := by
    refine (mul_le_mul_of_nonneg_left hq (show 0 ≤ Z₀ * |p| by positivity)).trans ?_
    nlinarith only [show 0 ≤ Z₀*A*x* |q| by positivity]
  have h₃ : C * |p| * |q| * (|p| + |q|) ≤ C*A^2*(y*(|p| * x)+x*(|q| * y)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hp hc) hq (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ |p| + |q|)).trans_eq ?_
    ring
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃))
    (abs_nonneg k)).trans_eq (by unfold Z₀; ring)

lemma mul_delta_meas {Z₁ : Type*} [MeasurableSpace Z₁] {φ ψ : Z₁ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hm : Measurable F)
    {J : Ω → ℝ} (hj : Measurable J) :
    Measurable (fun z => ∫ ω, delta F (φ z) (ψ z) (J ω) ∂P) := by
  have hj' : Measurable (fun q : Z₁ × Ω => J q.2) := hj.comp measurable_snd
  have hφ' : Measurable (fun q : Z₁ × Ω => φ q.1) := hφ.comp measurable_fst
  have hψ' : Measurable (fun q : Z₁ × Ω => ψ q.1) := hψ.comp measurable_fst
  exact (((hm.comp ((hj'.add hψ').add hφ')).sub
    (hm.comp (hj'.add hψ'))).sub ((hm.comp (hj'.add hφ')).sub
      (hm.comp hj'))).stronglyMeasurable.integral_prod_right' |>.measurable

def firstBudget (M C α β m : ℝ) :=
  |m| * D.bound * (b₀ D M * fluctScale α β) +
    C*D.bound^2 * (b₁ D M * fluctScale α β * (2-α))

theorem first_estimate (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (h : Smooth F d e C) (hF : ∀ x, |F x| ≤ C) (δ : ℝ) :
    |∫ ω, double α (kept D α β a b δ) (N ω) * F (J D α a b (N ω)) ∂P| ≤
    firstBudget D M C α β (∫ ω, e (J D α a b (N ω)) ∂P) := by
  let L := kept D α β a b δ
  let f := q D α a b
  let Y := fun ω => J D α a b (N ω)
  let V := fun v : Z × Z => L v.1 v.2 * ∫ ω, delta F (f v.1) (f v.2) (Y ω) ∂P
  have hL := kept_pair D hα h₂ hβ ha hb δ
  have hj := J_meas (N:=N) D α a b
  have hf := q_meas D α a b
  have hm : Measurable F :=
    (continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt).measurable
  obtain ⟨h₀,h₁⟩ := budgets D hα h₂ hβ ha hb hM hlim δ
  have hD := bound_nn D
  have ht := (h₀.mul (mul_nonneg (abs_nonneg (∫ ω, e (Y ω) ∂P)) hD)).add
    (h₁.mul (mul_nonneg h.nn (sq_nonneg D.bound)))
  have hV : Measurable V := hL.meas.mul (mul_delta_meas (hf.comp measurable_fst)
    (hf.comp measurable_snd) hm hj)
  have hq := q_bound D hα h₂ ha.le b
  have hw := mark_nn hα h₂ ha.le b
  have hu (v : Z × Z) :=
    rect_pair (P:=P) h hj hD (hw v.1.2.2) (hw v.2.2.2) (hq v.1) (hq v.2) (L v.1 v.2)
  have hi : Integrable V ((intensity 2 α).prod (intensity 2 α)) :=
    ht.1.mono' hV.aestronglyMeasurable (ae_of_all _ hu)
  rw [J,hL.dual hN hf (q_int D hα h₂ ha hb) hm hF]
  exact (congrArg (fun x : ℝ => |x|) (integral_prod V hi).symm).trans_le
    (ht.abs_int (H:=V) (ae_of_all _ hu))

end NonlinearEW.Sharp.Correction
