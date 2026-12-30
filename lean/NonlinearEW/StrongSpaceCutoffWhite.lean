import NonlinearEW.StrongSpaceWhiteExtension

/-!
# Each localized limit is the Hilbert integral of its point-mass or heat response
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
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : LevyIntegration.Noise 2 P} {W : ξ.Isonormal}
  {g₀ : ℝ} {ht : ∀ i, 0 < T i}

lemma noise_future (hq : 3/2 < q) (φ : Cutoff Space3) : (noiseInput hq φ).Future := by
  intro z hz
  apply eq_of_realTest
  intro ψ
  rw [← Input.project_val,noise_projection,ite_eq_right (not_lt.mpr hz),map_zero]

lemma noise_product (hq : 3/2 < q) (φ : Cutoff Space3) (ψ : 𝓢(Space3,ℂ)) :
    (noiseInput hq φ).project (realTest (-q) ψ) = noiseTest (compact (productTest φ ψ)) := by
  apply test_ext
  intro z
  rw [noise_projection,noiseTest_val]
  change _ = if 0 < z.1 then (productTest φ ψ (spaceTimeEquiv z)).re else 0
  rw [productTest_apply,Complex.smul_re,smul_eq_mul]

/-- Every smooth localization of the given white noise is the Hilbert
integral of the localized point mass, on the same sample space. -/
theorem noise_cutoff_white (hq : 3/2 < q) {Y : Ω → NoiseState q} (hm : Measurable Y)
    (hY : ∀ ψ, noiseRead ψ ∘ Y =ᵐ[P] Transport.white W (noiseTest ψ)) (φ : Cutoff Space3) :
    IsWhiteIntegral (noiseInput hq φ) W (fun ω => (Y ω).sectionAt φ) := by
  refine white_of_tests (noise_future hq φ)
    ((LocalDistribution.continuous_sectionAt φ).measurable.comp hm) fun ψ => ?_
  rw [noise_product]
  have hh := hY (compact (productTest φ ψ))
  filter_upwards [hh] with ω hω
  change (test (-q) ψ ((Y ω).sectionAt φ)).re = _
  rw [LocalDistribution.evaluate]
  exact hω

def heatResponse (g₀ : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 < t) (φ : Cutoff Space2) :=
  (heatInput hr φ ht).map (amplitude g₀ • ContinuousLinearMap.id ℝ _)

lemma heat_product (g₀ : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 < t) (φ : Cutoff Space2)
    (ψ : 𝓢(Space2,ℂ)) :
    (heatResponse g₀ hr ht φ).project (realTest (-r) ψ) =
      weighted g₀ ((compact (productTest φ ψ)).probe ht) := by
  apply test_ext
  intro z
  rw [heatResponse,Input.project_val,Input.map_val,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,eval_heat,weighted_val]
  rfl

lemma heat_future (g₀ : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 < t) (φ : Cutoff Space2) :
    (heatResponse g₀ hr ht φ).Future := by
  intro z hz
  apply eq_of_realTest
  intro ψ
  rw [←Input.project_val,heat_product,map_zero]
  exact weighted_future _ _ z hz

/-- The localized spatial limit is the Hilbert white-noise integral of
the heat response multiplied by the Edwards–Wilkinson amplitude. -/
theorem spatial_cutoff_white (hr : 0 < r) {Y : Ω → DistributionState ι κ r}
    (hm : Measurable Y) (hY : ∀ c, evaluate c ∘ Y =ᵐ[P] ew W g₀ (probe ht D c))
    (i : ι) (φ : Cutoff Space2) :
    IsWhiteIntegral (heatResponse g₀ hr (ht i) φ) W (fun ω => ((Y ω).1 i).sectionAt φ) := by
  have hc : Continuous (fun v : DistributionState ι κ r => (v.1 i).sectionAt φ) :=
    (LocalDistribution.continuous_sectionAt φ).comp ((continuous_apply i).comp continuous_fst)
  refine white_of_tests (heat_future g₀ hr (ht i) φ) (hc.measurable.comp hm) fun ψ => ?_
  rw [heat_product]
  refine EventuallyEq.trans ?_ (weighted_white W g₀ _).symm
  have hh := hY (.inl (i,compact (productTest φ ψ)))
  filter_upwards [hh] with ω hω
  change (test (-r) ψ (((Y ω).1 i).sectionAt φ)).re = _
  rw [LocalDistribution.evaluate]
  exact hω

variable {Y : Ω → JointState ι κ q r}

lemma noise_of_joint (hY : ∀ c, jointRead c ∘ Y =ᵐ[P]
    Transport.white W (Combined.kernel ht D c)) (ψ : CompactTest Space3) :
    noiseRead ψ ∘ (Prod.fst ∘ Y) =ᵐ[P] Transport.white W (noiseTest ψ) := hY (.inl ψ)

lemma spatial_of_joint (hY : ∀ c, jointRead c ∘ Y =ᵐ[P]
    Transport.white W (Combined.kernel ht D c)) (c : Choice ι κ) :
    evaluate c ∘ (Prod.snd ∘ Y) =ᵐ[P] ew W 0 (probe ht D c) := by
  have hh := hY (.inr c)
  have h₀ : amplitude 0 = 1 := by simp [amplitude,Positive.variance_zero]
  filter_upwards [hh] with ω hω
  rw [ew,h₀,one_mul]
  rcases c with ⟨i,ψ⟩|k <;> exact hω

theorem joint_cutoff_white (hq : 3/2 < q) (hr : 0 < r) (hm : Measurable Y)
    (hY : ∀ c, jointRead c ∘ Y =ᵐ[P] Transport.white W (Combined.kernel ht D c)) :
    (∀ φ, IsWhiteIntegral (noiseInput hq φ) W (fun ω => (Y ω).1.sectionAt φ)) ∧
    (∀ i φ, IsWhiteIntegral (heatResponse 0 hr (ht i) φ) W
      (fun ω => ((Y ω).2.1 i).sectionAt φ)) :=
  ⟨noise_cutoff_white hq (continuous_fst.measurable.comp hm) (noise_of_joint hY),
    spatial_cutoff_white hr (continuous_snd.measurable.comp hm) (spatial_of_joint hY)⟩

end NonlinearEW.StrongSpace
