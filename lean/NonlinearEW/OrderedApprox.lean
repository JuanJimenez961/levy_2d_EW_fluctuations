import NonlinearEW.OrderedSpatialLimit
import NonlinearEW.PositivePointEnergy
import NonlinearEW.PositiveSpatialEnergy

/-!
# The admissible approximation in the point and free cases

The parameter conditions are given directly by the radius of the
ordinary series and the denominator of its enlargement. Both the
variance and the first-moment error are bounds on actual random
variables for the original Poisson kernel.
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

structure AdmissibleData (α β L t T κ G : ℝ) : Prop extends RangeData α β L t T κ G where
  inside : zParam κ (β*L) (2-α) ∈ Ioo 0 radius
  denominator : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1

namespace AdmissibleData

theorem pointSeries (h : AdmissibleData α β L t T κ G) (m : Profile) (x : Fin 2 → ℝ) :
    SecondSeries (intensity 2 α) t
      (maskedKernel (weight β 0 L) 0 m.val (atomChi .point (2-α) (β*L) t β) (t,x)) :=
  NonlinearEW.Positive.point_second m.heatFlow.measurable (fun q hq => m.bound q hq.le)
    ENNReal.ofReal_ne_top (zero_lt_one.trans h.alpha).le h.upper h.coupling le_rfl
    h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator x

theorem freeSeries (h : AdmissibleData α β L t T κ G) (hB : SpatialEnds g φ B) (hf : B ≠ ∞) :
    SecondSeries (intensity 2 α) t
      (maskedSpatialKernel (weight β 0 L) 0 g (atomChi .free (2-α) (β*L) t β) t φ) :=
  NonlinearEW.Positive.free_second hB hf (zero_lt_one.trans h.alpha).le h.upper h.coupling le_rfl
    h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator

def point (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (m : Profile) (x : Fin 2 → ℝ) :=
  (h.pointSeries m x).value hN

def spatial (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (hB : SpatialEnds g φ B) (hf : B ≠ ∞) :=
  (h.freeSeries hB hf).value hN

theorem point_approx (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (m : Profile) (x : Fin 2 → ℝ) :
    Measurable (h.point hN m x) ∧ MemLp (h.point hN m x) 2 P ∧
    (∫ ω, h.point hN m x ω ∂P) = m.real (t,x) ∧
    (∫⁻ ω, ‖h.point hN m x ω - m.full N α β (t,x) ω‖ₑ ∂P) ≤
      m.val (t,x) * ENNReal.ofReal (approximationRate .point α κ (β*L) T) ∧
    (∫⁻ ω, ‖h.point hN m x ω - m.real (t,x)‖ₑ ^ 2 ∂P) ≤
      (ENNReal.ofReal m.size)^2 *
      ENNReal.ofReal (enlargedU (zParam κ (β*L) (2-α)) (T*(2-α)) - 1) := by
  have h₂ := h.pointSeries m x
  refine ⟨h₂.measurable_value hN,h₂.value_memLp hN,point_mean hN .point x h₂,
    h.point_bound hN m.heatFlow m.finite .point x h₂,?_⟩
  have he := h₂.variance_enorm hN
  simp only [maskedKernel,atomChi_zero,one_mul,heatKernel,heatProduct] at he
  refine he.trans_le ?_
  exact NonlinearEW.Positive.point_kernel_sum m.heatFlow.measurable
    (fun q hq => m.bound q hq.le) (zero_lt_one.trans h.alpha).le h.upper
    h.coupling le_rfl h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator x

theorem spatial_approx (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (m : Profile)
    (hB : SpatialEnds m.val φ B) (hf : B ≠ ∞) (htest : testMass m.val t φ ≠ ∞) :
    Measurable (h.spatial hN hB hf) ∧ MemLp (h.spatial hN hB hf) 2 P ∧
    (∫ ω, h.spatial hN hB hf ω ∂P) = (∫ x, φ x * m.real (t,x)) ∧
    (∫⁻ ω, ‖h.spatial hN hB hf ω - testFull N α β t m.val φ ω‖ₑ ∂P) ≤
      testMass m.val t φ * ENNReal.ofReal (approximationRate .free α κ (β*L) T) ∧
    (∫⁻ ω, ‖h.spatial hN hB hf ω - (∫ x, φ x * m.real (t,x))‖ₑ ^ 2 ∂P) ≤
      B * ENNReal.ofReal (T * (4*Real.pi*(2-α)) *
        enlargedC (zParam κ (β*L) (2-α)) (T*(2-α))) := by
  have h₂ := h.freeSeries hB hf
  refine ⟨h₂.measurable_value hN,h₂.value_memLp hN,spatial_mean hN .free h₂,
    h.spatial_bound hN m hB.test htest .free h₂,?_⟩
  have he := h₂.variance_enorm hN
  simp only [maskedSpatialKernel,atomChi_zero,one_mul,spatialKernel,heatKernel,heatProduct] at he
  refine he.trans_le ?_
  exact NonlinearEW.Positive.free_kernel_sum hB (zero_lt_one.trans h.alpha).le h.upper
    h.coupling le_rfl h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator

end AdmissibleData
end NonlinearEW.Ordered
