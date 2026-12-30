import NonlinearEW.CorrectionNonlinear
import NonlinearEW.CorrectionFrequency

/-! The two-frequency proof of the lower bound for the actual untruncated mild solution. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

lemma cancel (x y v c τ z u : ℝ) (hu : 0 < u) (ht : 0 < τ) :
    let A := Real.exp (-u^2*v/2)
    (x - y + u^2 * A * (v/(4*Real.pi))*z)/(τ+z)/(u^2*A) +
      ((y-A)/(u^2*A*τ) - (c+v/2*Real.log u)) * τ/(τ+z) =
    ((x-A)/(u^2*A) - (τ * (c+v/2*Real.log u) - v/(4*Real.pi)*z))/(τ+z) := by
  dsimp only
  rw [div_right_comm,← add_div]
  congr 1
  field_simp
  ring

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))


include hN ha hb hβ h hg

/-- The first-order real expansion for the mild observation, for every
fixed positive frequency. No positivity hypothesis on the test is used. -/
theorem real_expansion {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => frequencyError D
      ((P n).map (Flat.mildObservation D (N n) (α n) (β n))) (2-α n)
      (g (α n) (strength (α n) (β n))) u) atTop (𝓝 0) := by
  have he := (nonlinear_limit D hN ha hb hβ h hg u).div_const
    (u^2 * Real.exp (-u^2*(variance D:ℝ)/2))
  have hf := (linear_real D ha hb h hu).sub_const
    (constant D + (D.data.o.asTest.variance:ℝ)/2 * Real.log u)
  rw [sub_self] at hf
  have hk := small_factor (s := fun n => 2-α n) hf (sum_pos ha hb hβ)
    (fun n => ⟨(sub_pos.mpr (hb n)).le, le_add_of_nonneg_right
      (g_pos (hb n) (strength_pos (ha n) (hβ n))).le⟩)
  have ht := he.add hk
  rw [zero_div, add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [frequencyError,charFun_mild D (hN n) (ha n) (hβ n)]
  exact cancel _ _ _ _ _ _ _ hu (sub_pos.mpr (hb n))

theorem lower_bound (hv : 0 < (D.data.o.asTest.variance:ℝ)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (frequencyGap D * (2-α n + g (α n) (strength (α n) (β n)))) ≤
      wassersteinOne ((P n).map (Flat.mildObservation D (N n) (α n) (β n)))
        (gaussianReal 0 D.data.o.asTest.variance) :=
  frequency_lower D hv (fun n => sub_pos.mpr (hb n))
    (fun n => (g_pos (hb n) (strength_pos (ha n) (hβ n))).le)
    (real_expansion D hN ha hb hβ h hg zero_lt_one)
    (real_expansion D hN ha hb hβ h hg zero_lt_two)

end NonlinearEW.Sharp.Correction
