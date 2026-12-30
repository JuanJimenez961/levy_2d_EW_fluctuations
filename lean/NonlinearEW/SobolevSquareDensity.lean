import NonlinearEW.SobolevLocalDistribution

/-!
# Global L² representatives after localization and the order-zero Bessel potential space
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

open scoped Distributions
open TopologicalSpace
variable {s : ℝ}

variable {u : DistributionOn E}

/-- Ordinary local square integrability for distributions, tested on
the full space of compactly supported smooth functions. -/
def SquareLocal (u : DistributionOn E) :=
  ∃ f : E → ℂ, (∀ K, IsCompact K → MemLp f 2 (volume.restrict K)) ∧
    ∀ ψ : SmoothTests E, u ψ = ∫ x, ψ x * f x

def SquareDensity (u : DistributionOn E) (φ : Cutoff E) :=
  ∃ f : E → ℂ, MemLp f 2 volume ∧ ∀ ψ : 𝓢(E,ℂ), u (productTest φ ψ) = ∫ x, ψ x * f x

lemma squareDensity_iff (u : DistributionOn E) (φ : Cutoff E) :
    SquareDensity u φ ↔ ∃ v : H^{0}(E), ∀ ψ : 𝓢(E,ℂ),
      test 0 ψ v = u (productTest φ ψ) := by
  constructor
  · rintro ⟨f,hf,hv⟩
    refine ⟨BesselPotentialSpace.ofLp 0 (hf.toLp _), fun ψ => ?_⟩
    rw [test_apply,BesselPotentialSpace.toDistr_ofLp,neg_zero,besselPotential_zero,
      ContinuousLinearMap.id_apply,Lp.toTemperedDistribution_apply,hv]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [smul_eq_mul,hx])
  rintro ⟨v,hv⟩
  refine ⟨v.toLp,Lp.memLp _,fun ψ => ?_⟩
  have he := v.bessel_toDistr_eq_toLp
  rw [besselPotential_zero,ContinuousLinearMap.id_apply] at he
  rw [← hv,test_apply,he,Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]

lemma SquareLocal.cutoff (h : SquareLocal u) (φ : Cutoff E) : SquareDensity u φ := by
  obtain ⟨f,hf,hu⟩ := h
  let K := tsupport φ.val
  have hK : IsCompact K := φ.compact
  have hf' := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr (hf K hK)
  obtain ⟨C,hC⟩ := φ.smooth.continuous.bounded_above_of_compact_support φ.compact
  have hφ : MemLp φ.val ∞ volume :=
    memLp_top_of_bound φ.smooth.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  refine ⟨φ.val • K.indicator f,hφ.smul hf',fun ψ => ?_⟩
  rw [hu]
  apply integral_congr_ae
  filter_upwards with x
  rw [productTest_apply]
  change _ = ψ x * (φ.val x • K.indicator f x)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,smul_mul_assoc,mul_smul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul,zero_mul,mul_zero]

lemma squareDensity_zero (u : DistributionOn E) :
    (∀ φ : Cutoff E, SquareDensity u φ) ↔ ∃ v : Local E 0, distribution v = u := by
  constructor
  · intro h
    let v : LocalDistribution E 0 := ⟨u,fun φ => (squareDensity_iff _ _).mp (h φ)⟩
    exact ⟨v.windows,v.distribution_windows⟩
  rintro ⟨v,rfl⟩ φ
  apply (squareDensity_iff _ _).mpr
  obtain ⟨j,hj⟩ := eventually_atTop.mp (window_exhausts φ.compact)
  have hi : ∀ y : H^{0}(E), ∃ z : H^{0}(E), z.toDistr = φ.multiply y.toDistr := by
    let Q := fun s : ℝ => ∀ y : H^{s}(E), ∃ z : H^{s}(E), z.toDistr = φ.multiply y.toDistr
    change Q 0
    rw [← neg_zero]
    exact fun y => ⟨op le_rfl φ y,op_toDistr le_rfl φ y⟩
  obtain ⟨z,hz⟩ := hi (v.val j)
  refine ⟨z,fun ψ => ?_⟩
  rw [test_apply,hz,Cutoff.multiply_apply,distribution_eq v φ ψ hj,test_apply]

end Multiplier
end NonlinearEW.Sobolev
