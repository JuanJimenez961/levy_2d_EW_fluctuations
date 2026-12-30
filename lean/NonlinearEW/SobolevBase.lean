import NonlinearEW.HilbertCountable
import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Negative Sobolev spaces as Hilbert spaces of tempered distributions

We use the bundled Bessel potential spaces of Mathlib, with the Fourier
convention exp(-2πi⟪x,ξ⟫). They are regarded as real Hilbert spaces when
integrating against real noise. The underlying distribution and evaluation
on each Schwartz test are continuous linear maps.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

scoped instance realHilbert (s : ℝ) : InnerProductSpace ℝ H^{s}(E) :=
  InnerProductSpace.complexToReal

/-- Select the action from the real Hilbert structure for norm and continuity instances.
It agrees definitionally with multiplication by the image in ℂ. -/
scoped instance (priority := 1100) realSMul (s : ℝ) : SMul ℝ H^{s}(E) :=
  (realHilbert s (E := E)).toNormedSpace.toModule.toSMul

scoped instance measurableSpace (s : ℝ) : MeasurableSpace H^{s}(E) := borel _

scoped instance borelSpace (s : ℝ) : BorelSpace H^{s}(E) := ⟨rfl⟩

scoped instance secondCountable (s : ℝ) : SecondCountableTopology H^{s}(E) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toHomeomorph.secondCountableTopology

lemma continuous_toDistr (s : ℝ) : Continuous (fun v : H^{s}(E) => v.toDistr) := by
  have h : (fun v : H^{s}(E) => v.toDistr) =
      (fun v => besselPotential E ℂ (-s)
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2 v.toLp)) := by
    funext v
    rw [Lp.toTemperedDistributionCLM_apply]
    exact (BesselPotentialSpace.besselPotential_neg_toLp_eq (f := v)).symm
  rw [h]
  exact (besselPotential E ℂ (-s)).continuous.comp
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).continuous.comp
      (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).continuous)

def toDistrCLM (s : ℝ) : H^{s}(E) →L[ℂ] 𝓢'(E,ℂ) where
  toFun v := v.toDistr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_toDistr s

def test (s : ℝ) (ψ : 𝓢(E,ℂ)) : H^{s}(E) →L[ℝ] ℂ :=
  ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ).comp (toDistrCLM s)).restrictScalars ℝ

@[simp] lemma test_apply (s : ℝ) (ψ : 𝓢(E,ℂ)) (v : H^{s}(E)) :
    test s ψ v = v.toDistr ψ := rfl

def realTest (s : ℝ) (ψ : 𝓢(E,ℂ)) : H^{s}(E) →L[ℝ] ℝ :=
  Complex.reCLM.comp (test s ψ)

@[simp] lemma realTest_apply (s : ℝ) (ψ : 𝓢(E,ℂ)) (v : H^{s}(E)) :
    realTest s ψ v = (v.toDistr ψ).re := rfl

/-- Unitary Fourier coordinates for the Sobolev norm. -/
def spectrum (s : ℝ) : H^{s}(E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).trans (Lp.fourierTransformₗᵢ E ℂ)

@[simp] lemma spectrum_apply (s : ℝ) (v : H^{s}(E)) : spectrum s v = 𝓕 v.toLp := rfl

lemma norm_sq_L2 {A : Type*} [MeasurableSpace A] {μ : Measure A} (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ z, ‖v z‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma spectrum_eq {s : ℝ} (v : H^{s}(E)) :
    (spectrum s v : 𝓢'(E,ℂ)) =
      smulLeftCLM ℂ (fun z => ((1 + ‖z‖^2) ^ (s/2) : ℝ)) (𝓕 v.toDistr) := by
  rw [spectrum_apply, ← Lp.fourier_toTemperedDistribution_eq,
    ← v.bessel_toDistr_eq_toLp, fourier_besselPotential_eq_smulLeftCLM_fourier_apply]

end NonlinearEW.Sobolev
