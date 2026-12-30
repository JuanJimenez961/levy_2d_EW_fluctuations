import NonlinearEW.CorrectionLimits
import NonlinearEW.ExpansionSmooth

/-! The real part of the characteristic function after removing both cutoffs. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

lemma row_re (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hM : 1 ≤ M) (β u : ℝ) :
    rowError D P N α β M (wave u 0) (first u 0) (curvature u 0) =
      (cappedCF D P N α β M u).re - (linearCF D P N α M u).re -
      mixOne D P N α β M (first u 0) + u^2/2 * mixTwo D P N α β M (wave u 0) := by
  have hJ := (linear_spec D hN hα h₂
    (ceiling_pos hα h₂ hM)).mem.aestronglyMeasurable.aemeasurable
  have hY := (truncated_meas D N α β (ceiling α M)).aemeasurable (μ := P)
  have hess (x y : ℝ) : x^2/2 * curvature u 0 y =
      -(u^2/2) * (x^2 * wave u 0 y) := by unfold wave curvature; ring
  unfold cappedCF linearCF
  rw [wave_re u hY,wave_re u hJ]
  simp only [rowError,discrepancy,Expansion.error,hess,integral_const_mul,mixOne,mixTwo,
    capLinear,capSecond]
  ring

def nonlinearTerm (u z : ℝ) :=
  u^2 * Real.exp (-(u^2)*(variance D:ℝ)/2) * ((variance D:ℝ)/(4*Real.pi)) * z

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include hN ha hb hβ h hg

include hM in
lemma capped_limit (u : ℝ) :
    Tendsto (fun n => ((cappedCF D (P n) (N n) (α n) (β n) M u).re -
      (linearCF D (P n) (N n) (α n) M u).re +
      nonlinearTerm D u (g (α n) (strength (α n) (β n)))) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have he := smooth_limit D hN ha hb hβ h hg hM (wave_smooth u 0).1
    (fun x => (Real.abs_cos_le_one _).trans (freq_one u)) (wave_smooth u 0).2
    (B := fun n => 2-α n + g (α n) (strength (α n) (β n)))
    (fun n => le_add_of_nonneg_left (sub_pos.mpr (hb n)).le)
  have ht := (he.add (one_limit D hN ha hb hβ h hg hM u)).sub
    ((two_limit D hN ha hb hβ h hg hM u).const_mul (u^2/2))
  rw [mul_zero,add_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [row_re D (hN n) (ha n) (hb n) hM]
  unfold nonlinearTerm
  ring

/-- At first order the nonlinear correction is proportional to g, with
coefficient −v₀u² exp(−v₀u²/2)/(4π), for signed as well as positive tests. -/
theorem nonlinear_limit (u : ℝ) :
    Tendsto (fun n => ((fullCF D (P n) (N n) (α n) (β n) u).re -
      (signedCF D.data.o.asTest (α n) u).re +
      nonlinearTerm D u (g (α n) (strength (α n) (β n)))) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) :=
  transfer D hN ha hb hβ h u _ (fun _ hM => capped_limit D hN ha hb hβ h hg hM u)

end NonlinearEW.Sharp.Correction
