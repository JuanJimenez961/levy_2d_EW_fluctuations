import NonlinearEW.BiasCubic

/-! A one-sided use of the Mecke formula. All increments above the smaller mark cutoff have the correct sign. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

variable {X : Ω → ℝ} {u : ℝ}

def response (P : Measure Ω) (u : ℝ) (X : Ω → ℝ) (q : ℝ) :=
  ∫ ω, q * (F u (X ω+q) - F u (X ω)) ∂P

lemma response_int (P : Measure Ω) [IsProbabilityMeasure P] (u : ℝ) (hX : Measurable X)
    (q : ℝ) :
    Integrable (fun ω => q * (F u (X ω+q) - F u (X ω))) P :=
  ((Stein.bounded_int (hX.add_const q) (F_meas u) (F_bound _)).sub
    (Stein.bounded_int hX (F_meas u) (F_bound _))).const_mul _

lemma response_outer (P : Measure Ω) [IsProbabilityMeasure P] (u : ℝ) (hX : Measurable X)
    {μ : Measure Z} {f : Z → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun z => response P u X (f z)) μ := by
  have hz : Measurable (fun p : Z × Ω => f p.1) := hf.comp measurable_fst
  have hw : Measurable (fun p : Z × Ω => X p.2) := hX.comp measurable_snd
  have hm := hz.mul (((F_meas u).comp (hw.add hz)).sub ((F_meas u).comp hw))
  refine (hi.abs.mul_const Real.pi).mono'
    (hm.stronglyMeasurable.integral_prod_right' (ν:=P)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  have he := integral_mono (response_int P u hX (f z)).norm
    (integrable_const (|f z| * Real.pi)) (fun ω => by
      simp only [Real.norm_eq_abs,abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      linarith [F_bound u (X ω+f z),F_bound u (X ω)])
  simpa only [integral_const,probReal_univ,one_smul] using he

lemma response_lower (P : Measure Ω) [IsProbabilityMeasure P]
    (hu : 0 < u) (hX : Measurable X) (h : b ≤ C) (z : Z) :
    q D α a b z^2 * (∫ ω, dF u (X ω) ∂P) - u^2*|q D α a b z|^3 ≤
      response P u X (q D α a C z) := by
  have hi := Stein.bounded_int (P:=P) hX (dF_meas u) (dF_bound hu)
  have hh := integral_mono ((hi.const_mul (q D α a b z^2)).sub
    (integrable_const (u^2*|q D α a b z|^3))) (response_int P u hX (q D α a C z))
    (fun ω => term_inequality D hu h (X ω) z)
  simpa only [Pi.sub_apply,integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,response] using hh

theorem linear_mecke (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α) (h₂ : α < 2)
    (ha : 0 < a) (hb : a ≤ 2*Stein.cutoff α) (hC : 2*Stein.cutoff α ≤ b)
    (hu : 0 < u) :
    (varCut D α (2*Stein.cutoff α)-varCut D α a) *
      (∫ ω, dF u (J D α a b (N ω)) ∂P) - u^2 * (thirdCost D * (2-α)) ≤
      ∫ ω, J D α a b (N ω) * F u (J D α a b (N ω)) ∂P := by
  let X := fun ω => J D α a b (N ω)
  let m := ∫ ω, dF u (X ω) ∂P
  have hi := q_int D hα h₂ ha (hb.trans hC)
  have hm : Measurable X := J_meas D _ _ _
  have hh := J_int D hN hα h₂ ha (hb.trans hC)
  have hq := q_meas D α a b
  rw [Stein.mecke hN hq hi hm hh (ae_of_all _ fun _ => rfl) (F_meas u) (F_bound u)]
  have hs := q_square D hα h₂ ha hb
  have ht := q_cubic D hα h₂ ha.le
  have he := integral_mono ((hs.1.mul_const m).sub (ht.1.const_mul (u^2)))
    (response_outer P u hm hq hi) (response_lower D P hu hm hC)
  simp only [Pi.sub_apply,integral_sub (hs.1.mul_const _) (ht.1.const_mul _),
    integral_mul_const,integral_const_mul,hs.2] at he
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg u)) _) he

end NonlinearEW.Sharp.Bias
