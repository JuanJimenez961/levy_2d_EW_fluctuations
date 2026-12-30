import NonlinearEW.PositiveObservationResult

/-!
# Companion Lemma 5.1, normal approximation for spatial integrals

The horizon, end norms and coefficient bounds are fixed first. The
constant, orders, time cells and strictness threshold are uniform in
everything else, including the starting times and signed end functions.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Observations
universe u v

variable {G T D D₁ c₀ H V R : ℝ}

/-- A coefficient cap and a cardinality cap give the required uniform
bound on the sum of absolute coefficients. -/
theorem Observations.Bounds.of_card {ι : Type v} [Fintype ι] {m : ℕ}
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hR : 0 ≤ R) (c : ι → ℝ)
    (hm : Fintype.card ι ≤ m) (hc : ∀ i, |c i| ≤ R) :
    Bounds H V ((m:ℝ)*R) c := by
  refine ⟨hH,hV,?_⟩
  refine (Finset.sum_le_card_nsmul _ _ R (fun i _ => hc i)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hR

/-- An arbitrary uniform bound on the sum of absolute coefficients
suffices, even when the number of terms is unbounded. -/
theorem normal_approximation (hG : G ∈ Set.Ioo 0 critical) (hT : 0 < T)
    (hD : 0 < D) (hD₁ : 0 < D₁) (hc₀ : 0 < c₀) (H V R : ℝ) :
    ∃ s : Schedule G T D (max D₁ 1), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < β →
      c₀*τ^D ≤ κ → κ ≤ G → α*β^α = κ*τ^2 →
    ∃ r : Ready s.mesh α β κ (minimumCap T G/β) T G s.slack s.K c₀,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
      (hN : SatisfiesMecke N P (intensity 2 α))
      {ι : Type v} [Fintype ι] (a : ι → Input T H V) (c : ι → ℝ) (h : Bounds H V R c),
      ∃ S : Ω → ℝ, Estimates a c h hN r D₁ C S := by
  obtain ⟨s⟩ := schedule_exists hG hT hD.le (hD₁.trans_le (le_max_left _ 1))
  refine ⟨s,uniformCost s.mesh G s.slack (minimumCap T G) T s.K c₀ H V R,
    uniformCost_pos ..,?_⟩
  filter_upwards [s.ready_eventually hc₀] with τ hτ
  intro α β κ he hβ hl hu hz
  have r := hτ α β κ he hβ hl hu hz
  refine ⟨r,?_⟩
  intro Ω _ P _ N _ hN ι _ a c h
  exact ⟨_,estimates a c h hN r (le_max_right ..) (le_max_left ..)
    (by rw [Schedule.cap_eq hβ])⟩

/-- The finite-family formulation with independent bounds on cardinality
and coefficients. The four quantitative conclusions are the fields
`second`, `fourth`, `restrictedCLT` and `linearCLT` of `Observations.Estimates`.
The field `finite` identifies the sum of restricted ordered integrals. -/
theorem spatial_normal (hG : G ∈ Set.Ioo 0 critical) (hT : 0 < T)
    (hD : 0 < D) (hD₁ : 0 < D₁) (hc₀ : 0 < c₀)
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hR : 0 ≤ R) (m : ℕ) :
    ∃ s : Schedule G T D (max D₁ 1), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < β →
      c₀*τ^D ≤ κ → κ ≤ G → α*β^α = κ*τ^2 →
    ∃ r : Ready s.mesh α β κ (minimumCap T G/β) T G s.slack s.K c₀,
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
      (hN : SatisfiesMecke N P (intensity 2 α))
      {ι : Type v} [Fintype ι] (a : ι → Input T H V) (c : ι → ℝ)
      (hm : Fintype.card ι ≤ m) (hc : ∀ i, |c i| ≤ R),
      ∃ S : Ω → ℝ, Estimates a c (Bounds.of_card hH hV hR c hm hc) hN r D₁ C S := by
  obtain ⟨s,C,hC,hs⟩ := normal_approximation.{u,v} hG hT hD hD₁ hc₀ H V (m*R)
  refine ⟨s,C,hC,?_⟩
  filter_upwards [hs] with τ hτ
  intro α β κ he hβ hl hu hz
  obtain ⟨r,hr⟩ := hτ α β κ he hβ hl hu hz
  refine ⟨r,?_⟩
  intro Ω _ P _ N _ hN ι _ a c hm hc
  exact hr hN a c (Bounds.of_card hH hV hR c hm hc)

end NonlinearEW.Positive
