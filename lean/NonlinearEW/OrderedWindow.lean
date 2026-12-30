import NonlinearEW.OrderedUniform
import NonlinearEW.PositiveLongEnergy

/-!
# Restricting the approximation to recent times

The actual squared error is the sum of the kernel energies over
ordered rows with an early visit.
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
open NonlinearEW.Positive (early earlyConstant measurable_early)

section Recent

variable {X : Type} [MeasurableSpace X] [Zero X] {μ : Measure (Atom X)}
  {M : Kernel Ω (Atom X)} [IsSFiniteKernel M] [SigmaFinite μ]
  {K : ℕ → Path X → ℝ}

def recent (t r : ℝ) (K : ℕ → Path X → ℝ) (n : ℕ) : Path X → ℝ :=
  {p | early t r n p}ᶜ.indicator (K n)

omit [MeasurableSpace X] in
theorem recent_retains (t r : ℝ) (K : ℕ → Path X → ℝ) :
    Retains K (recent t r K) := by
  refine ⟨?_,fun n p => ?_⟩
  · simp [recent,early]
  · by_cases hp : early t r (n+1) p <;> simp [recent,hp]

omit [SigmaFinite μ] in
theorem SecondSeries.recentSeries (h : SecondSeries μ t K) (r : ℝ) :
    SecondSeries μ t (recent t r K) :=
  (recent_retains _ _ _).second h fun n =>
    (h.meas _).indicator (measurable_early _ _ n).compl

theorem SecondSeries.recent_distance (h : SecondSeries μ t K)
    (hN : SatisfiesMecke M P μ) (r : ℝ) :
    (∫⁻ ω, ‖h.value hN ω - (h.recentSeries r).value hN ω‖ₑ ^ 2 ∂P) =
      ∑' n, ∫⁻ p in {p | early t r (n+1) p}, ‖K (n+1) p‖ₑ ^ 2 ∂simplex μ (n+1) t := by
  rw [h.distance (h.recentSeries r) hN (recent_retains t r K).1]
  refine tsum_congr fun n => ?_
  rw [squareMass,← lintegral_indicator (measurable_early _ _ _)]
  refine lintegral_congr fun p => ?_
  by_cases hp : early t r (n+1) p <;> simp [recent,hp]

end Recent

namespace AdmissibleData

def window (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (m : Profile) (x : Fin 2 → ℝ) (r : ℝ) :=
  ((h.pointSeries m x).recentSeries r).value hN

theorem window_error (h : AdmissibleData α β L t T κ G)
    (hr : Region κ (β*L) (2-α) T G ρ) (hN : SatisfiesMecke N P (intensity 2 α))
    (m : Profile) (x : Fin 2 → ℝ) {r : ℝ} (hr₀ : 0 < r) (hrt : r ≤ t) :
    (∫⁻ ω, ‖h.point hN m x ω - h.window hN m x r ω‖ₑ ^ 2 ∂P) ≤
      (ENNReal.ofReal m.size)^2 *
        ENNReal.ofReal (earlyConstant G ρ T * κ * (2-α) * (1 + |Real.log r|)) := by
  rw [point,window,(h.pointSeries m x).recent_distance hN]
  exact NonlinearEW.Positive.early_uniform m.heatFlow.measurable
    (fun q hq => m.bound q hq.le) h.coupling le_rfl hr₀ hrt h.horizon h.scale hr x

end AdmissibleData
end NonlinearEW.Ordered
