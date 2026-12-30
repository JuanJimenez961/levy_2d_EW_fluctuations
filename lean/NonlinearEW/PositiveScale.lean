import NonlinearEW.PositiveProbeCost

/-!
# Matching the stable normalization to the quadratic normalization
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

variable {D c₀ : ℝ}

def scaleCost (c₀ D : ℝ) := |Real.log c₀|+D+1

theorem scaleCost_pos (hD : 0 ≤ D) (c₀ : ℝ) : 0 < scaleCost c₀ D := by
  unfold scaleCost
  positivity

def scaleRatio (κ α β : ℝ) := Real.sqrt (κ*(2-α)) / White.fluctScale α β

theorem Setup.scaleRatio_exp (h : Setup α β κ L b) (hk : 0 < κ) (ha : 1 < α) :
    scaleRatio κ α β = exp ((-log (κ*(2-α)))*(2-α)/(2*α)) := by
  have ht := h.tau
  have ha' := zero_lt_one.trans ha
  have hp := mul_pos hk ht
  rw [scaleRatio,Real.sqrt_eq_rpow,White.fluctScale,scale,h.coupling,
    show κ * (2-α)^2 / (2-α) = κ * (2-α) by field_simp,
    Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,← exp_sub]
  congr 1
  field_simp
  ring

theorem log_power_window (hc : 0 < c₀) (ht : 0 < τ) (hs : 1 ≤ ell τ)
    (hk : c₀ * τ^D ≤ κ) (hu : κ*τ ≤ 1) :
    0 ≤ -log (κ*τ) ∧ -log (κ*τ) ≤ scaleCost c₀ D * ell τ := by
  have hp := (mul_pos hc (Real.rpow_pos_of_pos ht D)).trans_le hk
  have hl := Real.log_le_log (show 0 < c₀ * τ^D * τ by positivity)
    (mul_le_mul_of_nonneg_right hk ht.le)
  rw [Real.log_mul (by positivity) ht.ne',Real.log_mul hc.ne' (by positivity),
    Real.log_rpow ht] at hl
  refine ⟨neg_nonneg.mpr (Real.log_nonpos (mul_pos hp ht).le hu),?_⟩
  have he := (neg_le_abs (log c₀)).trans (le_mul_of_one_le_right (abs_nonneg _) hs)
  unfold scaleCost ell at *
  linarith

theorem exp_small_cost {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) :
    1 ≤ exp x ∧ exp x ≤ 1+2*x := by
  have he := Real.add_one_le_exp (-x)
  rw [exp_neg] at he
  have hp : 0 < -x+1 := by linarith
  have hu : exp x ≤ 1/(-x+1) := by
    rw [one_div]
    exact (le_inv_comm₀ (exp_pos _) hp).mpr he
  refine ⟨one_le_exp_iff.mpr hx,hu.trans ((div_le_iff₀ hp).mpr ?_)⟩
  nlinarith

theorem scale_small_eventually (G c₀ D : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), G*τ ≤ 1 ∧ scaleCost c₀ D * smallScale τ ≤ 1 := by
  have h₁ : Tendsto (fun τ : ℝ => G*τ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul G
  have h₂ := smallScale_tendsto.const_mul (scaleCost c₀ D)
  rw [mul_zero] at h₂
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one),
    h₂.eventually (gt_mem_nhds zero_lt_one)] with τ h h'
  exact ⟨le_of_lt h,le_of_lt h'⟩

theorem Setup.scale_bound (h : Setup α β κ L b) (w : Region κ (β*L) (2-α) T G ρ)
    (hD : 0 ≤ D) (hc : 0 < c₀) (hk : c₀ * (2-α)^D ≤ κ) (hs : 1 ≤ ell (2-α))
    (hr : G*(2-α) ≤ 1 ∧ scaleCost c₀ D * smallScale (2-α) ≤ 1) :
    |scaleRatio κ α β| ≤ 2 ∧
    |scaleRatio κ α β - 1| ≤ scaleCost c₀ D * smallScale (2-α) := by
  have ha : 1 < α := by linarith [w.small]
  have ha' := zero_lt_one.trans ha
  have ht := h.tau
  have hℓ := zero_lt_one.trans_le hs
  have hp := scaleCost_pos hD c₀
  have hl := log_power_window hc ht hs hk
    ((mul_le_mul_of_nonneg_right w.bound ht.le).trans hr.1)
  have hn := mul_nonneg hl.1 ht.le
  have hu : -log (κ*(2-α)) * (2-α) / (2*α) ≤ scaleCost c₀ D * smallScale (2-α) / 2 := by
    apply div_le_div₀ _ _ (by norm_num) (by linarith)
    · exact mul_nonneg hp.le (smallScale_pos ht hs).le
    · refine (mul_le_mul_of_nonneg_right hl.2 ht.le).trans_eq ?_
      unfold smallScale
      ring
  have he := exp_small_cost (div_nonneg hn (by positivity)) (hu.trans
    (div_le_div_of_nonneg_right hr.2 (by norm_num)))
  rw [h.scaleRatio_exp w.lambda ha,abs_of_pos (exp_pos _),abs_of_nonneg (sub_nonneg.mpr he.1)]
  constructor <;> linarith [hr.2]

end NonlinearEW.Positive
