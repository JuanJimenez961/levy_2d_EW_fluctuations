import NonlinearEW.SobolevField
import NonlinearEW.HilbertBandProjection

/-!
# The band field is exactly the linear band plus its Hilbert remainder

A compact spatial multiplier can be transferred to any Schwartz test.
The resulting real test projections determine a Hilbert random variable
up to a single null set, even for an uncountable family of tests.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
open NonlinearEW.Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {s : ℝ}

lemma eq_of_realTest {v w : H^{s}(E)}
    (h : ∀ ψ, realTest s ψ v = realTest s ψ w) : v = w := by
  apply BesselPotentialSpace.ext
  ext ψ
  apply Complex.ext
  · exact h ψ
  · have hi := h (Complex.I • ψ)
    simpa only [realTest_apply,map_smul,smul_eq_mul,Complex.I_mul_re,neg_inj] using hi

lemma ae_eq_of_realTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → H^{s}(E)}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ ψ, ∀ᵐ ω ∂P, realTest s ψ (X ω) = realTest s ψ (Y ω)) : X =ᵐ[P] Y := by
  have hi := ae_all_closed (μ:=P) (hX.prodMk hY)
    (Q:=fun ψ v => realTest s ψ v.1 = realTest s ψ v.2)
    (fun ψ => isClosed_eq ((realTest s ψ).continuous.comp continuous_fst)
      ((realTest s ψ).continuous.comp continuous_snd)) h
  exact hi.mono (fun _ hω => eq_of_realTest hω)

namespace Planar
open NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β T e r ℓ : ℝ}
  {φ : Cutoff Space2}

def spatialTest (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) (x : Space 2) :=
  (φ.times ψ (toPlane x)).re

lemma spatialTest_meas (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) :
    Measurable (spatialTest φ ψ) :=
  Complex.continuous_re.measurable.comp ((φ.times ψ).continuous.measurable.comp toPlane.measurable)

lemma spatialTest_int (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) :
    Integrable (spatialTest φ ψ) :=
  ((toPlane_volume.integrable_comp_emb toPlane.measurableEmbedding).mpr (φ.times ψ).integrable).re

lemma spatialTest_bound (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ)) (x) :
    ‖spatialTest φ ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (φ.times ψ) :=
  (Complex.abs_re_le_norm _).trans ((φ.times ψ).norm_le_seminorm ℂ _)

lemma eval_spatial {u : Space 2 → ℝ} {v : H^{s}(Space2)}
    (hv : Represents (spatial φ u) v) (ψ : 𝓢(Space2,ℂ)) :
    realTest s ψ v = ∫ x, spatialTest φ ψ x * u x := by
  change RCLike.re (test s ψ v) = _
  rw [hv.eval,← integral_re (integrable_pairing hv.int ψ),
    ← toPlane_volume.integral_comp toPlane.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [spatial,spatialTest,Cutoff.times_apply,Complex.smul_re,smul_eq_mul,
    RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  change (ψ (toPlane x)).re * (φ.val (toPlane x) * u x) = _
  ring

lemma eval_heat (hr : 0 < r) (ht : 0 < T) (φ : Cutoff Space2) (ψ : 𝓢(Space2,ℂ))
    (z : SpaceTime 2) :
    realTest (-r) ψ ((heatInput hr φ ht).val z) =
      if z.1 ∈ Ioo 0 T then evolve (spatialTest φ ψ) (T-z.1) z.2 else 0 := by
  change RCLike.re (test (-r) ψ (heatObs hr φ T z)) = _
  rw [test_heatObs,← integral_re (integrable_pairing (profile_int φ T z) ψ),
    ← toPlane_volume.integral_comp toPlane.measurableEmbedding]
  split
  next hz =>
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [profile,ite_eq_left hz,slice,spatialTest,Cutoff.times_apply,Complex.smul_re,
      smul_eq_mul,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    change (ψ (toPlane x)).re * (φ.val (toPlane x) * density (T-z.1) z.2 x) = _
    ring
  next hz => simp [profile,hz]

lemma Row.band_eq (h : Row N P α β e T) (hr : 0 < r) (k : ℕ)
    {X : Ω → H^{-r}(Space2)} (hX : Version P φ (bandField N α β T k) X) :
    X =ᵐ[P] (heatInput hr φ h.time).bandApprox N α β (invLevel k) T := by
  apply ae_eq_of_realTest hX.meas ((heatInput hr φ h.time).bandApprox_meas _ _ _ _)
  intro ψ
  have he := (heatInput hr φ h.time).band_projection (realTest (-r) ψ)
    (eval_heat hr h.time φ ψ) h.mecke h.left h.right h.beta (invLevel_pos k)
    (inverse_le β k) (spatialTest_meas φ ψ) (spatialTest_int φ ψ) (spatialTest_bound φ ψ) h.time
  filter_upwards [hX.rep,he] with ω hω hω'
  exact (eval_spatial hω ψ).trans hω'

end Planar
end NonlinearEW.Sobolev
