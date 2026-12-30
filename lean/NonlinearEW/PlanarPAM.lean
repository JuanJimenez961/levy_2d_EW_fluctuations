import NonlinearEW.PAMRate

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


/-- The implicit constant is independent of the coupling. -/
theorem bound (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α) (h₂ : α<2)
    (hβ : 0<β) (h₁ : β≤1) (hc : cost α β (mid α) D.o.time ≤ 1/4)
    {X : Ω → ℝ} (hX : IsIntegral D.o.asTest α N P X) :
    ∫ ω, |D.normalized N α β ω - X ω| ∂P ≤
      ((∫ x, |D.o.test x|) * errorFactor D.f.C D.o.C D.o.time α) *
        (g α (strength α β) / scale α (strength α β)) := by
  have he := D.normalized_error hN hα hβ (mid_left h₂) (mid_right h₂) hc hX
  rw [D.error_eq hβ h₁ α h₂, mul_div_assoc, ← mul_assoc] at he
  exact he

section Limit
variable {α β : ℕ → ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Profile.Z} [∀ n, IsSFiniteKernel (N n)]

theorem nonlinear_comparison (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2) (hβ : ∀ n, 0<β n)
    (h : Tendsto α atTop (𝓝 2))
    (hr : Tendsto (fun n => cubicRatio (α n) (strength (α n) (β n))) atTop (𝓝 0))
    {X : (n : ℕ) → Ω n → ℝ} (hX : ∀ n, IsIntegral D.o.asTest (α n) (N n) (P n) (X n)) :
    Tendsto (fun n => ∫ ω, |D.normalized (N n) (α n) (β n) ω - X n ω| ∂P n)
      atTop (𝓝 0) := by
  have hg := g_limit h₂ h hr
  have hb := bias_limit ha h₂ (fun n => strength_pos (ha n) (hβ n)) h hr
  rw [Real.sqrt_zero] at hb
  have hh := ((error_factor_limit h D.o.pos D.f.C D.o.C).const_mul
    (∫ x, |D.o.test x|)).mul hb
  rw [mul_zero] at hh
  have hc := cost_limit ha h₂ hβ h D.o.pos hg
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => integral_nonneg (fun ω => abs_nonneg _)) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    beta_small ha (strength_limit h₂ h hg)] with n hn h₁
  exact D.bound (hN n) (ha n) (h₂ n) (hβ n) h₁ hn.le (hX n)

/-- The planar unregularized stable PAM, tested after applying a nonlinear
observable. The hypothesis on β is α β^α = o((2-α)^3). The only
probabilistic input is the Mecke identity for the driving random measure. -/
theorem gaussian_limit (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
    (ha : ∀ n, 1<α n) (h₂ : ∀ n, α n<2) (hβ : ∀ n, 0<β n)
    (h : Tendsto α atTop (𝓝 2))
    (hr : Tendsto (fun n => cubicRatio (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => D.normalized (N n) (α n) (β n))
      atTop id P (gaussianReal 0 D.o.asTest.variance) := by
  obtain ⟨X,hX,hG⟩ := D.o.gaussian_heat_limit hN ha h₂ h
  refine transfer_gaussian (b:=fun _ => 0) (fun n => (hX n).meas)
    (fun n => D.normalized_meas) ?_ hG tendsto_const_nhds ?_
  · intro n
    simp only [add_zero]
    exact (D.normalized_int (hN n) (ha n) (h₂ n) (hβ n).le).sub (hX n).int
  · simp only [add_zero]
    exact D.nonlinear_comparison hN ha h₂ hβ h hr hX

end Limit

end Data
end White
end NonlinearEW
