import NonlinearEW.SobolevRegularity
import NonlinearEW.SobolevWeak

/-!
# The fixed-time spatial EW limit in the regime g → 0

Each row is a version of the normalized predictable mild solution.
Convergence holds in the actual local negative Bessel potential topology
for every strictly positive loss r. In the limit all finite collections
of test functions are read against a common isonormal white noise.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Planar
open NonlinearEW.White
open NonlinearEW.Hilbert

variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) (Profile.Z)} [∀ n, IsSFiniteKernel (N n)]
  {T r e : ℝ} {φ : Cutoff Space2}
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
include hN ha h₂ hβ h hg

theorem local_mild_limit (hr : 0 < r) (ht : 0 < T) :
    ∃ (X : (n : ℕ) → Ω n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ n, LocalVersion (P n) (mild (N n) (α n) (β n) ht) (X n)) ∧
      FamilyLaw (fun j => heatInput hr (window Space2 j) ht)
        ((ν : Measure (Local Space2 (-r))).map Subtype.val) ∧
      TendstoInDistribution X atTop id P (ν : Measure (Local Space2 (-r))) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_mild_of_versions hN ha h₂ hβ h hg hr ht
    (Q:=fun _ => True) (Eventually.of_forall fun _ => trivial)
    (fun n _ j => mild_version (hN n) (ha n) (h₂ n) (hβ n).le hr ht (window Space2 j))
  exact ⟨X,ν,fun n => hX n trivial,hν,hlim⟩

/-- Spatial weak convergence with explicit identification on both sides. -/
theorem local_mild_convergence (hr : 0 < r) (ht : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ : LevyIntegration.Noise 2 P'} (W : ξ.Isonormal) :
    ∃ (X : (n : ℕ) → Ω n → Local Space2 (-r)) (ν : ProbabilityMeasure (Local Space2 (-r))),
      (∀ n, LocalVersion (P n) (mild (N n) (α n) (β n) ht) (X n)) ∧
      (∀ n (ψ : CompactTest Space2), ψ.realPair (-r) ∘ X n =ᵐ[P n]
        Flat.mildObservation (ψ.probe ht) (N n) (α n) (β n)) ∧
      (∀ {ι : Type*} [Fintype ι] (ψ : ι → CompactTest Space2),
        (ν : Measure (Local Space2 (-r))).map (Joint.vector fun i => (ψ i).realPair (-r)) =
        P'.map (Joint.vector fun i => Transport.ew W ((ψ i).probe ht))) ∧
      TendstoInDistribution X atTop id P (ν : Measure (Local Space2 (-r))) := by
  obtain ⟨X,ν,hX,hν,hlim⟩ := local_mild_limit hN ha h₂ hβ h hg hr ht
  exact ⟨X,ν,hX,fun n ψ => (hX n).observation ψ,
    fun {_} _ ψ => local_heat_white hr ht hν ψ W,hlim⟩

/-- Simultaneously, the comparison error tends to zero in each localized norm. -/
theorem local_mild_mean (hr : 0 < r) (ht : 0 < T) (φ : Cutoff Space2)
    {X Y : (n : ℕ) → Ω n → H^{-r}(Space2)}
    (hX : ∀ n, Version (P n) φ (mild (N n) (α n) (β n) ht) (X n))
    (hY : ∀ n, Hilbert.IsIntegral (heatInput hr φ ht) (α n) (N n) (P n) (Y n)) :
    Tendsto (fun n => ∫⁻ ω, ‖X n ω - Y n ω‖ₑ ∂P n) atTop (𝓝 0) := by
  have ht' := mild_compared hN ha h₂ hβ h hg hr ht (Eventually.of_forall hX) Y hY
  apply ht'.congr
  intro n
  rw [eLpNorm_one_eq_lintegral_eNorm ((hX n).meas.sub (hY n).meas).aestronglyMeasurable]
  rfl

end Planar
end NonlinearEW.Sobolev
