import NonlinearEW.OrderedSpatialKernel
import NonlinearEW.OrderedMasked
import NonlinearEW.OrderedSecond

/-!
# Signed spatial testing of restricted kernels

The integrability criterion is expressed directly in terms of the
heat mean. No regularity or compact support of the test is needed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open Finset
attribute [local irreducible] D profileVersion sol response
variable {d : ℕ} {α β a b s t c : ℝ} {n : ℕ}
  {w : ℝ → ℝ≥0∞} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N]
variable {F H : Env (Fin d → ℝ) → ℝ} {B : ℝ}
  {p : Path (Fin d → ℝ)} {χ : ℕ → Path (Fin d → ℝ) → ℝ}
variable {φ : (Fin d → ℝ) → ℝ}

def maskedSpatialKernel (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (t : ℝ) (φ : (Fin d → ℝ) → ℝ)
    (n : ℕ) (p : Path (Fin d → ℝ)) :=
  χ n p * spatialKernel w s g n t φ p

def maskedSpatial (α : ℝ) (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (t : ℝ) (φ : (Fin d → ℝ) → ℝ) :=
  chaos (intensity d α) t (maskedSpatialKernel w s g χ t φ)

def testMass (g : ℝ × (Fin d → ℝ) → ℝ≥0∞) (t : ℝ) (φ : (Fin d → ℝ) → ℝ) :=
  ∫⁻ x, ‖φ x‖ₑ * g (t,x)

theorem measurable_maskedSpatialKernel (hw : Measurable w) (hg : Measurable g) (s : ℝ)
    (hχ : Mask χ) (t : ℝ) (hφ : Measurable φ) (n : ℕ) :
    Measurable (maskedSpatialKernel w s g χ t φ n) :=
  (hχ.meas n).mul (measurable_spatialKernel hw hg s n t hφ)

theorem maskedSpatialKernel_eq (w : ℝ → ℝ≥0∞) (s : ℝ) (g : ℝ × (Fin d → ℝ) → ℝ≥0∞)
    (χ : ℕ → Path (Fin d → ℝ) → ℝ) (t : ℝ) (φ : (Fin d → ℝ) → ℝ)
    (n : ℕ) (p : Path (Fin d → ℝ)) :
    maskedSpatialKernel w s g χ t φ n p = ∫ x, φ x * maskedKernel w s g χ (t,x) n p := by
  simp only [maskedSpatialKernel,spatialKernel,maskedKernel,mul_left_comm (φ _)
    (χ n p),integral_const_mul]

theorem HeatData.masked_spatial_mass (h : HeatData α w s g c) (hχ : Mask χ) (t : ℝ)
    (hφ : Measurable φ) (n : ℕ) :
    (∫⁻ p, ‖maskedSpatialKernel w s g χ t φ n p‖ₑ ∂simplex (intensity d α) n t) ≤
      timeMass s c n t * testMass g t φ := by
  have hm : Measurable (fun u : Path (Fin d → ℝ) × (Fin d → ℝ) =>
      ‖φ u.2‖ₑ * heatProduct w s g n (t,u.2) u.1) :=
    (hφ.comp measurable_snd).eNorm.mul ((measurable_heatProduct h.meas h.harmonic.measurable s n).comp
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  have hi (p) : ‖maskedSpatialKernel w s g χ t φ n p‖ₑ ≤
      ∫⁻ x, ‖φ x‖ₑ * heatProduct w s g n (t,x) p := by
    rw [maskedSpatialKernel,eNorm_mul]
    exact (mul_le_mul' (hχ.enorm n p) (spatialKernel_le _ _ _ _ _ _ _)).trans_eq (one_mul _)
  refine (lintegral_mono hi).trans_eq ?_
  rw [lintegral_lintegral_swap hm.aemeasurable,testMass,
    ← lintegral_const_mul' _ _ (timeMass_finite _ _ _ _)]
  apply lintegral_congr
  intro x
  rw [lintegral_const_mul' _ _ (by finiteness),heat_mass h.meas h.harmonic h.mass n (t,x)]
  exact mul_left_comm _ _ _

theorem HeatData.spatial_first (h : HeatData α w s g c) (hχ : Mask χ)
    (ht : s ≤ t) (hφ : Measurable φ) (hf : testMass g t φ ≠ ∞) :
    FirstSeries (intensity d α) t (maskedSpatialKernel w s g χ t φ) := by
  refine ⟨measurable_maskedSpatialKernel h.meas h.harmonic.measurable s hχ t hφ,?_⟩
  refine ne_top_of_le_ne_top (factorial_summable (2*c*(t-s)) hf) (tsum_le_tsum fun n => ?_)
  rw [← timeMass_eq (mul_nonneg (by norm_num) h.nonneg) ht n,← timeMass_mul, mul_assoc]
  exact mul_le_mul' le_rfl (h.masked_spatial_mass hχ t hφ n)

end NonlinearEW.Ordered
