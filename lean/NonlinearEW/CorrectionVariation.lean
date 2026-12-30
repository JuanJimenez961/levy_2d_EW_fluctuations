import NonlinearEW.CorrectionRow

/-! The term with a single insertion gains a second factor of the fluctuation scale. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

def shift (F : ℝ → ℝ) (p q j : ℝ) := F (j+p+q)-F (j+p)
variable {d e : ℝ → ℝ}

lemma shift_meas (hm : Measurable F) (p q : ℝ) : Measurable (shift F p q) :=
  (hm.comp ((measurable_id.add_const p).add_const q)).sub (hm.comp (measurable_id.add_const p))

lemma shift_lip (h : Smooth F d e C) (p q x u : ℝ) :
    |shift F p q (x+u)-shift F p q x| ≤ C * |q| * |u| := by
  rw [shift,shift,add_right_comm x u p]
  exact Bias.mixed h.first h.second h.be q u (x+p)

lemma shift_bound (h : ∀ x, |F x| ≤ 1) (p q j : ℝ) : |shift F p q j| ≤ 1+1 :=
  delta_bound h _ _

lemma trans_meas (h : Smooth F d e C) : Measurable F :=
  (continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt).measurable

lemma v_limit (hN : SatisfiesMecke N P (intensity 2 α)) (hL : Pair α L)
    (hf : Measurable f) (hi : Integrable f (intensity 2 α))
    (h : Smooth F d e C) (hc : ∀ x, |F x| ≤ 1) {z : Z}
    (hr : Integrable (L z) (intensity 2 α))
    (ht : Integrable (fun y => L y z) (intensity 2 α))
    {R : ℝ}
    (hu : Budget (intensity 2 α) (fun y => |L z y| * |f y|) R)
    (hv : Budget (intensity 2 α) (fun y => |L y z| * |f y|) R)
    (p q : ℝ) :
    |∫ ω, variation α L z (N ω) * shift F p q (single α f (N ω)) ∂P| ≤
      2*C * |q| * R := by
  have hm := shift_meas (trans_meas h) p q
  have hb := shift_bound hc p q
  have hq := shift_lip h p q
  have hj := (hm.comp (single_meas (N:=N) α hf)).aestronglyMeasurable (μ:=P)
  have hb' := ae_of_all P fun ω => hb (single α f (N ω))
  have h₁ := single_int hN (hL.row z) hr
  have h₂ := single_int hN (hL.col z) ht
  have hp : 0 ≤ C * |q| := mul_nonneg h.nn (abs_nonneg _)
  simp only [variation,add_mul]
  erw [integral_add (h₁.mul_bdd hj hb') (h₂.mul_bdd hj hb')]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((deterministic_pair hN (hL.row z) hr hf hi hm hb hq hu.1).trans
      (mul_le_mul_of_nonneg_left hu.2 hp))
    ((deterministic_pair hN (hL.col z) ht hf hi hm hb hq hv.1).trans
      (mul_le_mul_of_nonneg_left hv.2 hp))).trans_eq (by ring)

def Vcost (α β M C : ℝ) := 2*C * (contraction D M * fluctScale α β)

lemma v_cost (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (hb : a ≤ b)
    (hM : 1 ≤ M) (hlim : b ≤ M * Stein.cutoff α)
    (h : Smooth F d e C) (hc : ∀ x, |F x| ≤ 1) (δ : ℝ) :
    ∀ᵐ z ∂intensity 2 α, ∀ p q' : ℝ,
      |∫ ω, variation α (kept D α β a b δ) z (N ω) * shift F p q' (J D α a b (N ω)) ∂P| ≤
        Vcost D α β M C * wt α a b z * |q'| := by
  have hl := kept_pair D hα h₂ hβ ha hb δ
  filter_upwards [hl.integ.prod_right_ae,hl.integ.prod_left_ae] with z hr ht
  intro p q'
  have hs := sides D hα h₂ hβ ha b δ z
  exact (v_limit hN hl (q_meas D α a b) (q_int D hα h₂ ha hb) h hc hr ht
    (hs.1.contract hα h₂ hβ ha.le hM hlim (hl.row z))
    (hs.2.contract hα h₂ hβ ha.le hM hlim (hl.col z)) p q').trans_eq
    (by unfold Vcost wt; ring)

end NonlinearEW.Sharp.Correction
