import NonlinearEW.CorrectionVariation

/-! The two mixed insertions and the diagonal term are bounded separately. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

variable {d e J₁ J₂ : ℝ → ℝ} {A V W X : Ω → ℝ}

lemma decomp (F : ℝ → ℝ) (p q k j s v w : ℝ) :
    twice (ψlim F) p q k j s v w - k*F j =
      s*delta F p q j + v*shift F p q j + w*shift F q p j +
      k*(F (j+q+p)-F j) := by
  unfold twice ψlim shift delta
  rw [add_right_comm j q p]
  ring

lemma impulse_estimate (h : Smooth F d e C) (hc : ∀ x, |F x| ≤ 1)
    (hA : Integrable A P) (hV : Integrable V P) (hW : Integrable W P) (hj : Measurable X)
    (p q k : ℝ) :
    |(∫ ω, twice (ψlim F) p q k (X ω) (A ω) (V ω) (W ω) ∂P) -
        k*(∫ ω, F (X ω) ∂P)| ≤
      C * |p| * |q| * (∫ ω, |A ω| ∂P) +
      |∫ ω, V ω * shift F p q (X ω) ∂P| +
      |∫ ω, W ω * shift F q p (X ω) ∂P| +
      |k| * (C * (|q|+|p|)) := by
  have hm := trans_meas h
  have hf : Integrable (fun ω => F (X ω)) P :=
    (integrable_const (μ:=P) (1:ℝ)).mono' (hm.comp hj).aestronglyMeasurable
      (ae_of_all _ fun _ => hc _)
  have hs : Integrable (fun ω => F (X ω+q+p)) P :=
    (integrable_const (μ:=P) (1:ℝ)).mono'
      (hm.comp ((hj.add_const q).add_const p)).aestronglyMeasurable
      (ae_of_all _ fun _ => hc _)
  have hv : Integrable (fun ω => V ω * shift F p q (X ω)) P :=
    hV.mul_bdd ((shift_meas hm p q).comp hj).aestronglyMeasurable
      (ae_of_all _ fun _ => shift_bound hc _ _ _)
  have hw : Integrable (fun ω => W ω * shift F q p (X ω)) P :=
    hW.mul_bdd ((shift_meas hm q p).comp hj).aestronglyMeasurable
      (ae_of_all _ fun _ => shift_bound hc _ _ _)
  have hu : Integrable (fun ω => A ω * delta F p q (X ω)) P :=
    hA.mul_bdd ((delta_meas hm p q).comp hj).aestronglyMeasurable
      (ae_of_all _ fun _ => Bias.mixed h.first h.second h.be p q _)
  have hk : Integrable (fun ω => k*(F (X ω+q+p)-F (X ω))) P := (hs.sub hf).const_mul _
  have he (ω) : twice (ψlim F) p q k (X ω) (A ω) (V ω) (W ω) =
        A ω*delta F p q (X ω) + V ω*shift F p q (X ω) + W ω*shift F q p (X ω) +
        k*(F (X ω+q+p)-F (X ω)) + k*F (X ω) :=
    sub_eq_iff_eq_add.mp (decomp ..)
  simp_rw [he]
  erw [integral_add (((hu.add hv).add hw).add hk) (hf.const_mul k),
    integral_const_mul,add_sub_cancel_right,integral_add' ((hu.add hv).add hw) hk,
    integral_add' (hu.add hv) hw,integral_add' hu hv]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl))
      le_rfl)) ?_)
  · rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) (hA.abs.const_mul _) ?_)
    filter_upwards with ω
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (Bias.mixed h.first h.second h.be _ _ _) (abs_nonneg _)
  · refine max_int fun ω => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((h.move _ _).trans ?_) (abs_nonneg _)
    rw [add_assoc,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) h.nn

end NonlinearEW.Sharp.Correction
