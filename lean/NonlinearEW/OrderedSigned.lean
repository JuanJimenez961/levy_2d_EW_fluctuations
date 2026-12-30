import NonlinearEW.OrderedEndpoint

/-!
# Spatial observations with signed end functions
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
variable {A A' B' : ℝ≥0∞} {m n : Profile}

def signedField (N : Kernel Ω (Atom (Fin 2 → ℝ))) (α β t : ℝ) (m n : Profile)
    (φ : (Fin 2 → ℝ) → ℝ) : Ω → ℝ :=
  test φ (fun x ω => m.full N α β (t,x) ω - n.full N α β (t,x) ω)

theorem signedField_ae (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (ht : 0 < t)
    (hm : Endpoint m φ A B) (hn : Endpoint n φ A' B') :
    signedField N α β t m n φ =ᵐ[P] testFull N α β t m.val φ - testFull N α β t n.val φ := by
  filter_upwards [hm.full_integrable hN ha ha' hβ ht,hn.full_integrable hN ha ha' hβ ht]
    with ω hω hω'
  exact (integral_congr_ae (ae_of_all _ fun _ => mul_sub _ _ _)).trans (integral_sub hω hω')

theorem AdmissibleData.signed_integral (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (hm : Endpoint m φ A B) (hn : Endpoint n φ A' B') :
    Estimate P (h.spatial hN hm.spatial hm.second - h.spatial hN hn.spatial hn.second)
      (signedField N α β t m n φ) (∫ x, φ x * (m.real (t,x) - n.real (t,x)))
      ((A + A') * ENNReal.ofReal (approximationRate .free α κ (β*L) T))
      (2 * (B + B') * ENNReal.ofReal (spatialConstant G ρ T * κ * (2-α))) := by
  have hs := h.signed_spatial hr hN m n hm.spatial hn.spatial hm.second hn.second
    (hm.finite h.pos) (hn.finite h.pos)
  have he : (∫ x, φ x * (m.real (t,x) - n.real (t,x))) =
      (∫ x, φ x * m.real (t,x)) - (∫ x, φ x * n.real (t,x)) :=
    (integral_congr_ae (ae_of_all _ fun _ => mul_sub _ _ _)).trans
      (integral_sub (hm.integrable h.pos) (hn.integrable h.pos))
  rw [he]
  refine ⟨hs.meas,?_,hs.square,hs.mean,?_,hs.variance⟩
  · exact test_meas hm.spatial.test
      ((full_slice m.heatFlow.measurable).sub (full_slice n.heatFlow.measurable))
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (hs.error.trans (mul_le_mul' (add_le_add (hm.bound _ h.pos) (hn.bound _ h.pos)) le_rfl))
    filter_upwards [signedField_ae hN h.alpha h.upper h.coupling.le h.pos hm hn] with ω hω
    rw [hω]

end NonlinearEW.Ordered
