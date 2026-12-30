import NonlinearEW.StrongSpaceMain
import NonlinearEW.OrderedMildPoint
import NonlinearEW.ThresholdTheorem
import NonlinearEW.ExpansionCharacteristic

/-!
# The flat planar parabolic Anderson model as the stability index tends to two

The probability spaces and the driving Poisson processes may vary with the
index. The coupling β is a coefficient of the equation. All rows use
the Lévy measure α z^(-1-α) dz on positive marks. The spatial field is
centered and divided by (α β^α/(2-α))^(1/α). The point value is unscaled.

The law of the spatial limit is determined by all finite projections.
`StrongSpace.spatial_ew` also gives their representation using one
isonormal process. The pointwise statement is a separate marginal limit.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Companion
open NonlinearEW.White NonlinearEW.StrongSpace NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
    {α β : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2))

include hN ha hb hβ h

/-- Companion Theorem 1.1. Spatial and one-point limits for flat initial data. -/
theorem main {g₀ : ℝ} (hg : g₀ ∈ Ico 0 Positive.critical)
    (hl : Tendsto (fun n => α n * β n ^ α n / (2-α n)^2) atTop (𝓝 g₀))
    {ι κ : Type*} [Countable ι] [Countable κ] {r : ℝ} (hr : 0 < r)
    {T : ι → ℝ} (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    (∃ (X : (n : ℕ) → Ω n → State ι κ r) (ν : ProbabilityMeasure (State ι κ r)),
      (∀ n, Sample (N n) (P n) (α n) (β n) ht D (X n)) ∧
      LimitLaw (r:=r) g₀ ht D ν ∧
      (∀ᵐ v ∂(ν : Measure (State ι κ r)), ∀ i, ¬ LocalL2 (v.1 i)) ∧
      TendstoInDistribution X atTop id P (ν : Measure (State ι κ r))) ∧
    (∀ (t : ℝ) (ht : 0 < t) (x : Space 2),
      TendstoInDistribution
        (fun n ω => predictableSolution (α n) (β n) (N n) (⟨t,ht.le⟩,ω) x)
          atTop (Thinning.lognormal g₀) P (gaussianReal 0 1)) :=
  ⟨spatial_limit hN ha hb hβ h hg hl hr ht D, Ordered.mild_point hN ha hb hβ h hl hg⟩

/-- Companion Theorem 1.2 for nonnegative tests of positive integral.
The signed rate is proved separately in `FlatCase.signed_rate`. Only tightness
and escape require the normalization to tend to zero. `Sharp.Bias.uniform_rate`
chooses the rate constants before quantifying over all sequences. -/
theorem sharp (D : Flat.Probe) (hn : ∀ x, 0 ≤ D.h x) (hm : 0 < ∫ x, D.h x) :
    let Y := fun n => Flat.mildObservation D (N n) (α n) (β n)
    let G := fun n => α n * β n ^ α n / (2-α n)^2
    let law := gaussianReal 0 D.data.o.asTest.variance
    (Tendsto (fun n => fluctScale (α n) (β n)) atTop (𝓝 0) →
      (IsTightMeasureSet (range (fun n => (P n).map (Y n))) ↔ Threshold.below G) ∧
      (Threshold.above G → ∀ R : ℝ, 0 < R →
        Tendsto (fun n => (P n).real {ω | |Y n ω| ≤ R}) atTop (𝓝 0))) ∧
    (TendstoInDistribution Y atTop id P law ↔ Tendsto G atTop (𝓝 0)) ∧
    (Tendsto G atTop (𝓝 0) → ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      let rate := 2-α n + G n
      let distance := wassersteinOne ((P n).map (Y n)) law
      ENNReal.ofReal (c*rate) ≤ distance ∧ distance ≤ ENNReal.ofReal (C*rate)) := by
  obtain ⟨c,C,hc,hC,he⟩ := Sharp.Bias.uniform_rate D hm
  exact ⟨fun hs => ⟨Threshold.tightness hN ha hb hβ h hs D hn hm,
    fun hg _ hR => Threshold.critical_escape hN ha hb hβ h hs D hn hm hg hR⟩,
    Threshold.unmodified_iff hN ha hb hβ h D hn hm,
    fun hg => ⟨c,C,hc,hC,he hN ha hb hβ h hg⟩⟩

end NonlinearEW.Companion
