import NonlinearEW.HilbertMecke
import NonlinearEW.UniformPoisson

/-!
# Predictable compensated Bochner integrals

We use the same atom-insertion notion of predictability as StablePAM.
Integrability of the scalar norm suffices for both Bochner integrals,
and every real linear projection recovers the scalar compensated integral.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

/-- Measurability and invariance under atom insertion at the present or later times. -/
structure Jump (A H : Type*) [MeasurableSpace A] [MeasurableSpace H] where
  val : Atom A → Measure (Atom A) → H
  meas : Measurable (uncurry val)
  pred : ∀ z y m, z.1 ≤ y.1 → val z (m + Measure.dirac y) = val z m

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} [IsFiniteMeasure P] {N : Kernel Ω (Atom A)} [IsSFiniteKernel N]
  {μ : Measure (Atom A)} [SigmaFinite μ]

namespace Jump

variable (G : Jump A H)

def compensated (μ m : Measure (Atom A)) : H := centered (fun z => G.val z m) μ m

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H]
    [IsSFiniteKernel N] in
lemma sample_meas : Measurable (fun p : Ω × Atom A => G.val p.2 (N p.1)) :=
  G.meas.comp (measurable_snd.prodMk (N.measurable.comp measurable_fst))

omit [CompleteSpace H] in
lemma measurable : Measurable (fun ω => G.compensated μ (N ω)) := by
  have hm := (G.sample_meas (N := N)).stronglyMeasurable
  have h₁ := StronglyMeasurable.integral_kernel_prod_right' (κ := N) hm
  have h₂ := hm.integral_prod_right' (ν := μ)
  exact h₁.measurable.sub h₂.measurable

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
lemma ae_integrable (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, Integrable (fun z => G.val z (N ω)) (N ω) ∧
      Integrable (fun z => G.val z (N ω)) μ := by
  have h : IsPredictableFun (fun z m => ‖G.val z m‖) :=
    fun z y m h => congrArg norm (G.pred z y m h)
  have he := ae_integrable_of_mecke hM (G := fun z m => ‖G.val z m‖) G.meas.norm
    (by simp) h (by simpa only [eNorm_norm] using hi)
  filter_upwards [he] with ω hω
  have hm : Measurable (fun z => G.val z (N ω)) :=
    G.meas.comp (measurable_id.prodMk measurable_const)
  exact ⟨(integrable_norm_iff hm.aestronglyMeasurable).mp hω.1,
    (integrable_norm_iff hm.aestronglyMeasurable).mp hω.2⟩

omit [CompleteSpace H] [SecondCountableTopology H] in
lemma first_moment (hM : MeckeOn univ N P μ) :
    (∫⁻ ω, ‖G.compensated μ (N ω)‖ₑ ∂P) ≤
      2 * ∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P := by
  have hm : Measurable (fun p : Atom A × Ω => ‖G.val p.1 (N p.2)‖ₑ) :=
    (G.sample_meas.comp measurable_swap).eNorm
  have hd : Measurable (fun p : Atom A × Ω => ‖G.val p.1 (N p.2 + Measure.dirac p.1)‖ₑ) :=
    (G.meas.comp (measurable_fst.prodMk ((N.measurable.comp measurable_snd).add
      (Measure.measurable_dirac.comp measurable_fst)))).eNorm
  have he : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P := by
    rw [hM.mecke (fun z m => ‖G.val z m‖ₑ) (by simp) hm hd]
    simp_rw [G.pred _ _ _ le_rfl]
    exact lintegral_lintegral_swap hm.aemeasurable
  have hn := (G.sample_meas (N := N)).eNorm.lintegral_kernel_prod_right' (κ := N)
  refine (lintegral_mono fun ω => eNorm_sub_le.trans (add_le_add
    (eNorm_integral_le_lintegral_eNorm (μ := N ω) (fun z => G.val z (N ω)))
    (eNorm_integral_le_lintegral_eNorm (μ := μ) (fun z => G.val z (N ω))))).trans ?_
  rw [lintegral_add_left hn,he,two_mul]

omit [CompleteSpace H] [SecondCountableTopology H] in
def project (L : H →L[ℝ] ℝ) : Jump A ℝ where
  val z m := L (G.val z m)
  meas := L.continuous.measurable.comp G.meas
  pred z y m h := congrArg L (G.pred z y m h)

lemma projection_ae (L : H →L[ℝ] ℝ) (hM : MeckeOn univ N P μ)
    (hi : (∫⁻ ω, ∫⁻ z, ‖G.val z (N ω)‖ₑ ∂μ ∂P) ≠ ∞) :
    ∀ᵐ ω ∂P, L (G.compensated μ (N ω)) = compInt (G.project L).val μ (N ω) := by
  filter_upwards [G.ae_integrable hM hi] with ω hω
  rw [compensated,centered,map_sub,← L.integral_comp_comm hω.1,← L.integral_comp_comm hω.2]
  rfl

end Jump
end NonlinearEW.Hilbert
