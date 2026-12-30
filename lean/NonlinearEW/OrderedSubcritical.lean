import NonlinearEW.OrderedLognormal
import NonlinearEW.ThinEscape

/-!
# Fixed-strength subcritical comparison laws

Specialization to the exact strength used in the thinning argument.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered

open NonlinearEW.White (Profile strength)
open NonlinearEW.Thinning (betaAt betaAt_pos strength_betaAt subcriticalLaws)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : (n : ℕ) → Kernel (Ω n) (Compensator.Jump 2)} [∀ n, IsSFiniteKernel (N n)]
    {α : ℕ → ℝ} (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))

include hN in
theorem subcritical_laws (hα : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2)
    (ht : Tendsto α atTop (𝓝 2)) : subcriticalLaws P N α := by
  intro v hv q hq
  have ha : Approach α (fun n => betaAt (α n) v) (fun _ => v) v :=
    ⟨fun n => zero_lt_one.trans (hα n),h₂,fun n => betaAt_pos (hα n) (h₂ n) hv.1,
      fun _ => hv.1,fun n => strength_betaAt (hα n) hv.1,ht,tendsto_const_nhds⟩
  exact ha.point_law hN hv hq q.2

end NonlinearEW.Ordered
