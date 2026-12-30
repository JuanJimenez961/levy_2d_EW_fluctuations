import NonlinearEW.LinearRate

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)

section Limit
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

theorem affine_comparison (haff : D.Affine) (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2) (hβ : ∀ n, 0<β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, IsIntegral D.o.asTest (α n) (N n) (P n) (X n)) :
    Tendsto (fun n => ∫ ω, |D.normalized (N n) (α n) (β n) ω - X n ω| ∂P n)
      atTop (𝓝 0) := by
  have hh := D.oneCost_limit ha h₂ hβ h hg
  have hc := cost_limit ha h₂ hβ h D.o.pos hg
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => integral_nonneg (fun ω => abs_nonneg _)) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with n hn
  exact D.affine_bound haff (hN n) (ha n) (hβ n) (mid_left (h₂ n)) (mid_right (h₂ n)) hn.le (hX n)

/-- The linear observation for every α β^α = o((2-α)^2). -/
theorem affine_gaussian (haff : D.Affine) (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2) (hβ : ∀ n, 0<β n)
    (h : Tendsto α atTop (𝓝 2))
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => D.normalized (N n) (α n) (β n))
      atTop id P (gaussianReal 0 D.o.asTest.variance) := by
  obtain ⟨X,hX,hG⟩ := D.o.gaussian_heat_limit hN ha h₂ h
  refine transfer_gaussian (b:=fun _ => 0) (fun n => (hX n).meas)
    (fun n => D.normalized_meas) ?_ hG tendsto_const_nhds ?_
  · intro n
    simp only [add_zero]
    exact (D.normalized_int (hN n) (ha n) (h₂ n) (hβ n).le).sub (hX n).int
  · simp only [add_zero]
    exact D.affine_comparison haff hN ha h₂ hβ h hg hX

end Limit


end Data
end White
end NonlinearEW
