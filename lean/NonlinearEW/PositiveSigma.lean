import NonlinearEW.PositiveLinearCoupling

/-!
# Identification of the Gaussian coefficient at the linear-coupling threshold
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter Real Asymptotics
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open NonlinearEW.White (strength fluctScale)


def betaStar := √(2*π*exp (-eulerMascheroniConstant))

theorem betaStar_pos : 0 < betaStar := by
  unfold betaStar
  positivity

theorem critical_formula : critical = 4 * π * exp (-eulerMascheroniConstant) := rfl

theorem betaStar_eq : 2 * betaStar^2 = critical := by
  rw [betaStar,Real.sq_sqrt (by positivity),critical_formula]
  ring

theorem betaStar_iff {b : ℝ} (hb : 0 ≤ b) :
    2*b^2 < critical ↔ b < betaStar := by
  rw [betaStar,Real.lt_sqrt hb,critical_formula]
  constructor <;> intro h <;> linarith

theorem betaStar_above {b : ℝ} (hb : 0 ≤ b) :
    critical ≤ 2*b^2 ↔ betaStar ≤ b := by
  simpa only [not_lt] using (betaStar_iff hb).not

theorem betaStar_subcritical {b : ℝ} (hb : b ∈ Ico 0 betaStar) :
    2*b^2 ∈ Ico 0 critical :=
  ⟨by positivity,(betaStar_iff hb.1).mpr hb.2⟩

theorem series_threshold {k : ℝ} (hk : 0 ≤ k) :
    (Summable (fun n : ℕ => d n * (k/(4*π))^n) ↔ k < critical) ∧
    (Summable (fun n : ℕ => dFixed n * (k/(4*π))^n) ↔ k < critical) := by
  have hp : (0:ℝ) < 4*π := by positivity
  rw [free_summable_iff (div_nonneg hk hp.le),fixed_summable_iff (div_nonneg hk hp.le),
    div_lt_iff₀ hp,mul_comm radius,critical]
  simp

theorem betaStar_series {b : ℝ} (hb : 0 ≤ b) :
    (Summable (fun n : ℕ => d n * (b^2/(2*π))^n) ↔ b < betaStar) ∧
    (Summable (fun n : ℕ => dFixed n * (b^2/(2*π))^n) ↔ b < betaStar) := by
  rw [← betaStar_iff hb,show b^2/(2*π) = 2*b^2/(4*π) by ring]
  exact series_threshold (by positivity)

/-- Both equations with Euler's constant and the exponential integral,
including uniqueness of the two positive parameters. -/
theorem constants_iff {k x s : ℝ} (hk : k ∈ Ioo 0 critical) :
    (0 < x ∧ (∫ w in Ioi x, exp (-w)/w) = log (4*π*exp (-eulerMascheroniConstant)/k) ∧
      0 < s ∧ s^2 = (4*π/k) * x * exp x) ↔
    x = A (k/(4*π)) ∧ s = sigma k := by
  obtain ⟨hx,he,hu⟩ := A_characterization hk
  have hs := sigma_pos (Ioo_subset_Ico_self hk)
  have hh := sigma_formula hk
  constructor
  · rintro ⟨hp,hq,hr,hz⟩
    have hx' := hu x hp hq
    rw [hx',← hh] at hz
    exact ⟨hx',by nlinarith⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hx,he,hs,hh⟩

theorem sigma_series {k : ℝ} (hk : k ∈ Ico 0 critical) :
    HasSum (fun n : ℕ => d (n+1) * (k/(4*π))^n) (sigma k ^ 2) := by
  rw [sigma_sq hk,variance]
  exact density_series ⟨div_nonneg hk.1 (by positivity),
    (div_lt_iff₀ (by positivity : 0 < 4*π)).mpr (by rw [mul_comm radius]; exact hk.2)⟩

theorem sigma_lower {k : ℝ} (hk : k ∈ Ico 0 critical) : 1 + k/(2*π) ≤ sigma k^2 := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => mul_nonneg (d_pos i).le
    (pow_nonneg (div_nonneg hk.1 (by positivity)) _)) (sigma_series hk)
  simpa [Finset.sum_range_succ,show k/(2*π) = 2*(k/(4*π)) by ring] using h

theorem sigma_at_betaStar :
    Tendsto (fun b : ℝ => sigma (2*b^2)) (𝓝[<] betaStar) atTop := by
  have hh : Tendsto (fun b : ℝ => 2*b^2) (𝓝[<] betaStar) (𝓝[<] critical) := by
    have he : Tendsto (fun b : ℝ => b) (𝓝[<] betaStar) (𝓝 betaStar) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [betaStar_eq] using (he.pow 2).const_mul (2:ℝ)
    · filter_upwards [Ioo_mem_nhdsLT betaStar_pos] with b hb
      exact (betaStar_iff hb.1.le).mpr hb.2
  exact tendsto_sigma_critical.comp hh

theorem A_coupling_expansion :
    (fun k => A (k/(4*π)) - k/(4*π)) =O[𝓝[>] 0] (fun k : ℝ => k^2) := by
  have ht : Tendsto (fun k : ℝ => k/(4*π)) (𝓝[>] 0) (𝓝[>] 0) := by
    have h : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.div_const (4*π),?_⟩
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    exact div_pos hk (by positivity : (0:ℝ) < 4*π)
  refine (A_expansion.comp_tendsto ht).trans ?_
  refine IsBigO.of_bound ((4*π)^2)⁻¹ (Eventually.of_forall fun k => ?_)
  dsimp
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),div_pow,div_eq_inv_mul]

end NonlinearEW.Positive
