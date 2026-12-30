import NonlinearEW.PositiveObservationRate

/-!
# The four estimates with a single constant

The constant does not depend on the profiles, times, coefficients,
noise strength, index set or probability space.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
open NonlinearEW.White (Profile)
attribute [local irreducible] StablePAM.heat evolve
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}
variable {H U : ℝ}
variable {T : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive.Normal
variable {G ρ : ℝ} {ι : Type*} [Fintype ι]
variable {V s d u₀ : ℝ} {φ ψ : Plane → ℝ}
open NonlinearEW.Compensator

variable {q K A D E c₀ : ℝ} {x : Mesh q A D E}

namespace Observations
variable (a : ι → Input T H V) (c : ι → ℝ)
variable {R : ℝ}

variable {D₁ C : ℝ}

def uniformCost (x : Mesh q A D E) (G ρ M T K c₀ H V R : ℝ) :=
  1 + |nearCost x G ρ M T K H V R| + |fourthBound G ρ T c₀ H V R| +
    |normalBound G ρ T c₀ H V R| + |linearBound x G ρ M T K c₀ H V R|

theorem uniformCost_pos (x : Mesh q A D E) (G ρ M T K c₀ H V R : ℝ) :
    0 < uniformCost x G ρ M T K c₀ H V R := by
  unfold uniformCost
  positivity

theorem uniformCost_le (x : Mesh q A D E) (G ρ M T K c₀ H V R : ℝ) :
    nearCost x G ρ M T K H V R ≤ uniformCost x G ρ M T K c₀ H V R ∧
    fourthBound G ρ T c₀ H V R ≤ uniformCost x G ρ M T K c₀ H V R ∧
    normalBound G ρ T c₀ H V R ≤ uniformCost x G ρ M T K c₀ H V R ∧
    linearBound x G ρ M T K c₀ H V R ≤ uniformCost x G ρ M T K c₀ H V R := by
  unfold uniformCost
  generalize nearCost x G ρ M T K H V R = a
  generalize fourthBound G ρ T c₀ H V R = b
  generalize normalBound G ρ T c₀ H V R = d
  generalize linearBound x G ρ M T K c₀ H V R = e
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [le_abs_self a,le_abs_self b,le_abs_self d,
    le_abs_self e,abs_nonneg a,abs_nonneg b,abs_nonneg d,abs_nonneg e]

/-- The restricted sum is a finite sum of normalized, strictly restricted
ordered integrals. The spatial factor of each restricted kernel is evaluated
at its latest vertex. The masked variable uses the original early and late
end factors. -/
structure Estimates (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (D₁ C : ℝ) (Z : Ω → ℝ) : Prop where
  solution : Integrable (X a c N α β) P
  masked : MemLp (Y a c hN r) 2 P
  same_mean : (∫ ω, X a c N α β ω ∂P) = ∫ ω, Y a c hN r ω ∂P
  finite : Z = restricted hN r.setup (control a c h) r.tuned.region.horizon.le
    (x.orders (2-α)) (x.cells (2-α))
  zero : Centered P Z
  second : (∫ ω, |Z ω - centered P (Y a c hN r) (√(κ*(2-α))) ω|^2 ∂P) +
      |(∫ ω, Z ω ^ 2 ∂P) - variance κ * energy a c| ≤ C * logScale (2-α)
  fourth : (∫ ω, Z ω^4 ∂P) ≤ C
  restrictedCLT : wassersteinOne (P.map Z) (gaussianReal 0 (∫ ω, Z ω^2 ∂P).toNNReal) ≤
    ENNReal.ofReal (C * (2-α)^D₁)
  linearCLT : wassersteinOne (P.map (centered P (X a c N α β) (White.fluctScale α β)))
      (gaussianReal 0 (variance κ * energy a c).toNNReal) ≤
    ENNReal.ofReal (C * √(logScale (2-α)))

theorem estimates (h : Bounds H V R c) (hN : SatisfiesMecke N P (intensity 2 α))
    (r : Ready x α β κ L T G ρ K c₀) (he : 1 ≤ E) (hd : D₁ ≤ E)
    (hC : uniformCost x G ρ (β*L) T K c₀ H V R ≤ C) :
    Estimates a c h hN r D₁ C (S a c h hN r) := by
  obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := uniformCost_le x G ρ (β*L) T K c₀ H V R
  have hc := (uniformCost_pos ..).le.trans hC
  have ht := r.setup.tau
  have hu : smallScale (2-α) ≤ logScale (2-α) := by
    rw [logScale_eq]
    exact le_add_of_nonneg_left ht.le
  refine ⟨X_int a c hN r.alpha r.setup.upper r.setup.beta.le,Y_mem a c hN r,
    (X_mean a c hN r.alpha r.setup.upper r.setup.beta.le).trans (Y_mean a c hN r).symm,
    rfl,S_centered a c h hN r,?_,(S_fourth a c h hN r).trans (hc₂.trans hC),?_,?_⟩
  · simp only [sq_abs]
    exact (S_close a c h hN r).trans (mul_le_mul (hc₁.trans hC) hu r.tuned.step.le hc)
  · exact (S_distance a c h hN r).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (hc₃.trans hC) (Real.rpow_le_rpow_of_exponent_ge ht r.tau_one hd)
        (Real.rpow_nonneg ht.le _) hc))
  · exact (X_distance a c h hN r he).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul (hc₄.trans hC) (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _) hc))

end Observations
end NonlinearEW.Positive
