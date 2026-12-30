import NonlinearEW.ExpansionComplex

/-! Characteristic-function expansion at a fixed upper cutoff, with no lower cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Kernel (Ω n) Z} [∀ n, IsSFiniteKernel (N n)]
  {α β : ℕ → ℝ} {C M : ℝ} (D : Flat.Probe)
  (hN : ∀ n, SatisfiesMecke (N n) (P n) (intensity 2 (α n)))
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

def difference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Kernel Ω Z) (α β M u : ℝ) :=
  complexError P u (truncated D N α β (ceiling α M))
    (linear D P N α (ceiling α M)) (second D P N α β (ceiling α M) (gap α))

include hN ha hb hβ h hg hM

theorem complex_limit (u : ℝ) {B : ℕ → ℝ}
    (hB : ∀ n, g (α n) (strength (α n) (β n)) ≤ B n) :
    Tendsto (fun n => difference D (P n) (N n) (α n) (β n) M u / (B n : ℂ))
      atTop (𝓝 0) := by
  have hh (θ : ℝ) := (Complex.continuous_ofReal.tendsto _).comp
    (smooth_limit D hN ha hb hβ h hg hM (wave_smooth u θ).1
      (fun _ => (Real.abs_cos_le_one _).trans (freq_one u)) (wave_smooth u θ).2 hB)
  have ht := (hh 0).add ((hh (Real.pi/2)).mul_const Complex.I)
  rw [Complex.ofReal_zero,zero_mul,add_zero] at ht
  have hs : Tendsto (fun n => M * fluctScale (α n) (β n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (scale_limit hb h hg).const_mul M
  refine ht.congr' ?_
  filter_upwards [hs.eventually_lt_const zero_lt_one] with n hn
  have hm := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos (ha n) (hb n))
  have hJ := (linear_spec D (hN n) (ha n) (hb n) hm).mem
  have hS := (second_spec D (hN n) (ha n) (hb n) (hβ n) hM le_rfl
    (gap_pos (hb n)) (gap_bound (ha n) (hb n)).1 (Sharp.ceiling_le (ha n) (hb n)
      (hβ n) hn.le) hm).mem
  have hp := parts u (truncated_meas D (N n) (α n) (β n) (M*Stein.cutoff (α n))).aemeasurable
    hJ.aestronglyMeasurable.aemeasurable hS
  simp only [comp_apply,rowError,discrepancy,difference,ceiling,
    ← hp.1,← hp.2,Complex.ofReal_div,div_mul_eq_mul_div,← add_div,Complex.re_add_im]

/-- The mixed characteristic-function expansion with a remainder o(g). -/
theorem second_order (u : ℝ) :
    Tendsto (fun n => difference D (P n) (N n) (α n) (β n) M u /
      (g (α n) (strength (α n) (β n)) : ℂ)) atTop (𝓝 0) :=
  complex_limit D hN ha hb hβ h hg hM u fun _ => le_rfl

/-- Display eq:cosD in the companion, with the sum of the two error scales. -/
theorem characteristic_limit (u : ℝ) :
    Tendsto (fun n => difference D (P n) (N n) (α n) (β n) M u /
      ((↑(2-α n + g (α n) (strength (α n) (β n)))) : ℂ)) atTop (𝓝 0) :=
  complex_limit D hN ha hb hβ h hg hM u fun n =>
    le_add_of_nonneg_left (sub_pos.mpr (hb n)).le

end NonlinearEW.Sharp.Expansion
