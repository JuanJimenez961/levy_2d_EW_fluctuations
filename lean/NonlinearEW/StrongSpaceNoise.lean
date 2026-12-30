import NonlinearEW.StrongSpaceClassical

/-!
# Normalized stable noise as a distribution, with simultaneous Hilbert-valued localizations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace


open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
open NonlinearEW.Hilbert
variable {q : ℝ}

abbrev NoiseState (q : ℝ) := LocalDistribution Space3 (-q)

scoped instance noiseMeasurable (q : ℝ) : MeasurableSpace (NoiseState q) := borel _
scoped instance noiseBorel (q : ℝ) : BorelSpace (NoiseState q) := ⟨rfl⟩

def noiseHomeomorph (hq : 3/2 < q) : Local Space3 (-q) ≃ₜ NoiseState q :=
  LocalDistribution.homeomorph (by linarith)

def noiseRead (ψ : CompactTest Space3) (v : NoiseState q) :=
  (v.action (smoothTest ψ)).re

lemma noiseRead_eq (hq : 3/2 < q) (ψ : CompactTest Space3) :
    noiseRead ψ ∘ noiseHomeomorph hq = ψ.realPair (-q) := by
  funext x
  exact congrArg Complex.re (distribution_compact _ _)

lemma noiseRead_continuous (hq : 3/2 < q) (ψ : CompactTest Space3) :
    Continuous (noiseRead (q:=q) ψ) := by
  have hc := ψ.continuous_realPair (-q)
  rw [←noiseRead_eq hq] at hc
  simpa only [comp_def,Homeomorph.apply_symm_apply] using hc.comp (noiseHomeomorph hq).symm.continuous

lemma noise_localize (hq : 3/2 < q) (φ : Cutoff Space3)
    (hq' : 0 ≤ q) :
    (noiseInput hq (window Space3 (level φ))).map ((op hq' φ).restrictScalars ℝ) =
      noiseInput hq φ := by
  apply input_ext
  intro z
  apply BesselPotentialSpace.ext
  ext ψ
  change (op hq' φ ((noiseInput hq (window Space3 (level φ))).val z)).toDistr ψ = _
  rw [op_toDistr,Cutoff.multiply_apply,
    ←test_apply,←test_apply,test_noiseInput,test_noiseInput,Cutoff.times_apply,smul_smul]
  by_cases hz : z ∈ halfSpace
  · simp only [noiseWeight,indicator_of_mem hz,comp_apply]
    by_cases hφ : φ.val (spaceTimeEquiv z) = 0
    · rw [hφ,mul_zero]
    have hw := (eventually_atTop.mp (window_exhausts φ.compact)).choose_spec (level φ)
      le_rfl _ (subset_tsupport _ hφ)
    rw [hw,one_mul]
  · simp [noiseWeight,hz]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β t : ℝ}

structure NoiseSample (N : Kernel Ω Profile.Z) (P : Measure Ω) (α : ℝ)
    (hq : 3/2 < q) (X : Ω → NoiseState q) : Prop where
  meas : Measurable X
  cutoff : ∀ φ, Hilbert.IsIntegral (noiseInput hq φ) α N P (fun ω => (X ω).sectionAt φ)
  tested : ∀ ψ, NonlinearEW.IsIntegral (noiseTest ψ) α N P (noiseRead ψ ∘ X)

lemma noise_sample (hq : 3/2 < q) (hN : SatisfiesMecke N P (intensity 2 α)) (ha : 1 < α)
    {X : Ω → Local Space3 (-q)}
    (hX : ∀ j, Hilbert.IsIntegral (noiseInput hq (window Space3 j)) α N P
      (fun ω => (X ω).val j)) :
    NoiseSample N P α hq (noiseHomeomorph hq ∘ X) := by
  have hm : Measurable X := by
    have mm : Measurable (fun ω => (X ω).val) := Measurable.of_eval fun j => (hX j).meas
    exact mm.subtype_mk (h:=fun ω => (X ω).property)
  refine ⟨(noiseHomeomorph hq).measurable.comp hm,fun φ => ?_,fun ψ => ?_⟩
  · have hq' : 0 ≤ q := by linarith
    have hh := (hX (level φ)).map ((op hq' φ).restrictScalars ℝ) hN ha
    rw [noise_localize hq φ hq'] at hh
    have he (ω) : ((noiseHomeomorph hq ∘ X) ω).sectionAt φ =
        ((op hq' φ).restrictScalars ℝ) ((X ω).val (level φ)) :=
      LocalDistribution.sectionAt_fromWindows hq' _ _
    simp_rw [he]
    exact hh
  · rw [←comp_assoc,noiseRead_eq hq]
    exact local_noise_integral hq hN ha hX ψ

end NonlinearEW.StrongSpace
