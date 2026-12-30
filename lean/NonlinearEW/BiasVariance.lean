import NonlinearEW.SharpUpper
import NonlinearEW.SharpSecondThinMarks

/-! The variance of the compensated linear term on a band of marks. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)


lemma variance_scaled (hα : 1 < α) (h₂ : α < 2) (hM : 0 ≤ M) :
    varCut D α (M*Stein.cutoff α) = (variance D:ℝ)*M^(2-α) :=
  congrArg ((variance D:ℝ) * ·) (Thin.markMass_eq hα h₂ hM)

/-- A variance bound uniform over an increasing upper cutoff. -/
theorem J_second (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (ha : 0 < a) (hM : 0 ≤ M)
    (hb : a ≤ M*Stein.cutoff α) (hl : M^(2-α) ≤ 2) :
    Integrable (fun ω => J D α a (M*Stein.cutoff α) (N ω)^2) P ∧
      (∫ ω, J D α a (M*Stein.cutoff α) (N ω)^2 ∂P) ≤ 2*(variance D:ℝ) := by
  let b := M*Stein.cutoff α
  have h := First.const (P:=P) (N:=N) (q_meas D α a b) (q_int D hα h₂ ha hb)
  have hx : ∀ z, |q D α a b z| ≤ D.bound * M := fun z =>
    (q_bound D hα h₂ ha.le b z).trans (mul_le_mul_of_nonneg_left
      (mark_le hα h₂ hM le_rfl a z.2.2) (bound_nn D))
  have hv := lintegral_compInt_sq_le_of_sigmaFinite (meckeOn_of_satisfiesMecke hN univ)
    h.meas (fun z _ => hx z) (mul_nonneg (bound_nn D) hM) h.pred h.finite
  have hs := q_square D hα h₂ ha hb
  simp only [lintegral_const,measure_univ,mul_one,← eNorm_pow] at hv
  have hi : Integrable (fun ω => J D α a b (N ω)^2) P :=
    ⟨((J_meas D α a b).pow_const 2).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (hv.trans_lt hs.1.2)⟩
  refine ⟨hi,le_trans (b:=∫ z, q D α a b z^2 ∂intensity 2 α) ?_ ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hs.1 (ae_of_all _ fun _ => sq_nonneg _)]
    simpa only [Real.eNorm_eq_ofReal (sq_nonneg _)] using! hv
  rw [hs.2,variance_scaled D hα h₂ hM,mul_comm 2]
  exact (sub_le_self _ (varCut_nn D hα h₂ ha.le)).trans (mul_le_mul_of_nonneg_left hl
    (NNReal.coe_nonneg _))

end NonlinearEW.Sharp.Bias
