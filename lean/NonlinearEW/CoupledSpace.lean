import NonlinearEW.CoupledSpaceWeak

/-!
# Joint spatial convergence of the stable input and the Edwards–Wilkinson solution
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Coupled

open NonlinearEW.StrongSpace
open NonlinearEW.White NonlinearEW.Sobolev NonlinearEW.Sobolev.Planar
open scoped BesselPotentialSpace RealInnerProductSpace SchwartzMap
universe u w
variable {ι : Type u} {κ : Type w} {T : ι → ℝ} {r : ℝ} {D : κ → Flat.Probe}
open NonlinearEW.Sobolev.Multiplier
open scoped Distributions
variable {q : ℝ}
variable [Countable ι] [Countable κ]
variable {α β : ℕ → ℝ} {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
  {P : (n : ℕ) → Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ωn n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  {g₀ : ℝ} (hg₀ : g₀ ∈ Ico 0 Positive.critical)
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 g₀))

include hN ha hb hβ h hg₀ hg

/-- Joint convergence in the local negative Sobolev spaces of the
original stable input and the predictable solution. The countable
family of positive times can be augmented with arbitrary bounded
integrable scalar tests. Each limiting coordinate uses the original
white input and the solution also uses an independent white input. -/
theorem space_limit (hf : FiniteLimit α β N P g₀) (hq : 3/2 < q) (hr : 0 < r)
    (ht : ∀ i, 0 < T i) (D : κ → Flat.Probe) :
    ∃ (X : (n : ℕ) → Ωn n → JointState ι κ q r) (Y : Ω → JointState ι κ q r),
      (∀ n, JointSample (N n) (P n) (α n) (β n) hq ht D (X n)) ∧ Measurable Y ∧
      (∀ c, jointRead c ∘ Y =ᵐ[probability] mixed g₀ ht D c) ∧
      (∀ᵐ ω ∂probability, ∀ i, ¬ SquareLocal ((Y ω).2.1 i).action) ∧
      TendstoInDistribution X atTop Y P probability := by
  let := noise_polish hq
  let := distribution_polish (ι:=ι) (κ:=κ) hr.le
  let := joint_polish (ι:=ι) (κ:=κ) hq hr
  obtain ⟨X,μ,hX,_,hx⟩ := noise_distribution_limit hN ha hb h hq
  obtain ⟨U,ν,hU,_,he,hu⟩ := spatial_limit hN ha hb hβ h hg₀ hg hr ht D
  let Z (n : ℕ) (ω : Ωn n) : JointState ι κ q r := (X n ω,distributions hr.le (U n ω))
  have hU' (n) := (hU n).distribution_sample hr.le
  have hu' := transport_weak hr.le hu
  obtain ⟨hm,hT⟩ := tight_pair (fun n => (hX n).meas) (fun n => (hU' n).meas) hx hu'
    (fun z => (z : JointState ι κ q r)) continuous_id
  obtain ⟨Y,hY,hc,hlim⟩ := space_of_tight (X:=Z) (g₀:=g₀) (ht:=ht) (D:=D) hq hr hm hT
    (fun {_} _ c => hf.projections hN ha hβ hr hX hU c)
  refine ⟨Z,Y,fun n => ⟨hm n,hX n,hU' n⟩,hY,hc,?_,hlim⟩
  have he' := transport_endpoint hr.le he
  have hs : Continuous (Prod.snd : JointState ι κ q r → DistributionState ι κ r) := continuous_snd
  have hy := tendstoInDistribution_unique _ (hlim.continuous_comp hs) hu'
  rw [Measure.map_id] at hy
  rw [←hy] at he'
  exact ae_of_ae_map (hs.measurable.comp hY).aemeasurable he'

end NonlinearEW.Coupled
