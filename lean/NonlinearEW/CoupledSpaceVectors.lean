import NonlinearEW.CoupledWhite
import NonlinearEW.StrongSpaceReality

/-!
# Finite mixed projections of the distribution-valued processes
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

/-- The finite-dimensional input to the spatial convergence argument.
It suffices to use indices in the bottom universe. -/
def FiniteLimit (α β : ℕ → ℝ) {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (N : (n : ℕ) → Kernel (Ωn n) Profile.Z) [∀ n, IsSFiniteKernel (N n)]
    (P : (n : ℕ) → Measure (Ωn n)) [∀ n, IsProbabilityMeasure (P n)] (g₀ : ℝ) : Prop :=
  ∀ {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (G : I → Test 2) (_ : ∀ i, Transport.future (G i)) (D : K → Flat.Probe)
    (X : I → (n : ℕ) → Ωn n → ℝ)
    (_ : ∀ i n, IsIntegral (G i) (α n) (N n) (P n) (X i n)),
    TendstoInDistribution (fun n => Joint.vector
      (Sum.elim (fun i => X i n) (fun j => (D j).fluctuation (N n) (α n) (β n)))) atTop
      (Joint.vector (Sum.elim (fun i => W (G i)) (fun j => output g₀ (D j)))) P probability

end NonlinearEW.Coupled
