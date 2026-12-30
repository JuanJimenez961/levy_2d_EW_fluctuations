import NonlinearEW.OrderedEstimate

/-!
# Uniform and fixed-cap estimates for admissible approximations
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
open NonlinearEW.Positive (Region U pointConstant bridgeConstant spatialConstant
  pointCorrection bridgeCorrection)
variable {ρ : ℝ}

theorem admissible_of_region (hr : Region κ (β*L) (2-α) T G ρ)
    (hβ : 0 < β) (hM : minimumCap T G ≤ β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) :
    AdmissibleData α β L t T κ G :=
  ⟨⟨by linarith [hr.small],by linarith [hr.pos],hβ,hM,ht,hT,hk,hr.bound⟩,
    hr.inside,hr.denominator⟩

namespace AdmissibleData

theorem point_uniform (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (m : Profile) (x : Fin 2 → ℝ) :
    Estimate P (h.point hN m x) (m.full N α β (t,x)) (m.real (t,x))
      (m.val (t,x) * ENNReal.ofReal (approximationRate .point α κ (β*L) T))
      ((ENNReal.ofReal m.size)^2 * ENNReal.ofReal (pointConstant G ρ T * κ)) := by
  obtain ⟨hm,hl,he,h₁,h₂⟩ := h.point_approx hN m x
  exact ⟨hm,m.full_at _,hl,he,h₁,h₂.trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hr.point_variance))⟩

theorem spatial_uniform (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (m : Profile) (hB : SpatialEnds m.val φ B) (hf : B ≠ ∞)
    (htest : testMass m.val t φ ≠ ∞) :
    Estimate P (h.spatial hN hB hf) (testFull N α β t m.val φ)
      (∫ x, φ x * m.real (t,x))
      (testMass m.val t φ * ENNReal.ofReal (approximationRate .free α κ (β*L) T))
      (B * ENNReal.ofReal (spatialConstant G ρ T * κ * (2-α))) := by
  obtain ⟨hm,hl,he,h₁,h₂⟩ := h.spatial_approx hN m hB hf htest
  exact ⟨hm,testFull_meas hB.profile hB.test,hl,he,h₁,h₂.trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hr.spatial_variance))⟩

theorem bridge_uniform (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (x y : Fin 2 → ℝ) :
    Estimate P (h.bridge hN x y) (ratio N α β 0 y (t,x)) 1
      (ENNReal.ofReal (approximationRate .bridge α κ (β*L) T))
      (ENNReal.ofReal (bridgeConstant G ρ T * κ)) := by
  obtain ⟨hm,hl,he,h₁,h₂⟩ := h.bridge_approx hN x y
  exact ⟨hm,(kernel_meas_at _ _ _).div_const _,hl,he,h₁,h₂.trans
    (ENNReal.ofReal_le_ofReal hr.bridge_variance)⟩

theorem point_fixed (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (x : Fin 2 → ℝ) :
    (∫ ω, h.point hN Profile.flat x ω ^ 2 ∂P) ≤
      U (κ/(4*Real.pi)) + pointCorrection G ρ T (β*L) * κ * (2-α) := by
  obtain ⟨-,hl,he,-,h₂⟩ := h.point_approx hN Profile.flat x
  have he' : Profile.flat.real (t,x) = 1 := ENNReal.toReal_one
  rw [he'] at he
  rw [he',show Profile.flat.size = 1 by rfl,ENNReal.ofReal_one,one_pow,one_mul] at h₂
  rw [square_eq_variance hl he,one_pow]
  refine (add_le_add_left (variance_real hl h₂ (sub_nonneg.mpr hr.enlargedU_one)) _).trans ?_
  rw [sub_add_cancel]
  exact hr.point_fixed

theorem bridge_fixed (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (x y : Fin 2 → ℝ) :
    (∫ ω, h.bridge hN x y ω ^ 2 ∂P) ≤
      U (κ/(4*Real.pi)) ^ 2 + bridgeCorrection G ρ T (β*L) * κ * (2-α) := by
  obtain ⟨-,hl,he,-,h₂⟩ := h.bridge_approx hN x y
  rw [square_eq_variance hl he,one_pow]
  refine (add_le_add_left (variance_real hl h₂
    (sub_nonneg.mpr (one_le_pow₀ hr.enlargedU_one))) _).trans ?_
  rw [sub_add_cancel]
  exact hr.bridge_fixed

theorem signed_point (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (m n : Profile) (x : Fin 2 → ℝ) :
    Estimate P (h.point hN m x - h.point hN n x)
      (m.full N α β (t,x) - n.full N α β (t,x)) (m.real (t,x) - n.real (t,x))
      ((m.val (t,x) + n.val (t,x)) * ENNReal.ofReal (approximationRate .point α κ (β*L) T))
      (2 * ((ENNReal.ofReal m.size)^2 + (ENNReal.ofReal n.size)^2) *
        ENNReal.ofReal (pointConstant G ρ T * κ)) := by
  simpa only [add_mul,mul_assoc] using (h.point_uniform hr hN m x).sub
    (h.point_uniform hr hN n x)

theorem signed_spatial (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (m n : Profile) {B' : ℝ≥0∞}
    (hB : SpatialEnds m.val φ B) (hB' : SpatialEnds n.val φ B')
    (hf : B ≠ ∞) (hf' : B' ≠ ∞)
    (htest : testMass m.val t φ ≠ ∞) (htest' : testMass n.val t φ ≠ ∞) :
    Estimate P (h.spatial hN hB hf - h.spatial hN hB' hf')
      (testFull N α β t m.val φ - testFull N α β t n.val φ)
      ((∫ x, φ x * m.real (t,x)) - (∫ x, φ x * n.real (t,x)))
      ((testMass m.val t φ + testMass n.val t φ) *
        ENNReal.ofReal (approximationRate .free α κ (β*L) T))
      (2 * (B + B') * ENNReal.ofReal (spatialConstant G ρ T * κ * (2-α))) := by
  simpa only [add_mul,mul_assoc] using (h.spatial_uniform hr hN m hB hf htest).sub
    (h.spatial_uniform hr hN n hB' hf' htest')

end AdmissibleData
end NonlinearEW.Ordered
