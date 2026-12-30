import NonlinearEW.CorrectionEnergyLimits

/-! # Second-order asymptotics of the retained pair energy -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
open EnergyChange

variable (D : Flat.Probe) {α β : ℕ → ℝ} {M : ℝ}
  (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
  (h : Tendsto α atTop (𝓝 2))
  (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0))
  (hM : 1 ≤ M)

include ha hb hβ h hg hM

/-- The term of order g has coefficient v₀/(2π). No condition on g/τ
is needed. In particular this holds along sequences with g = o(τ). -/
theorem keptMass_limit :
    Tendsto (fun n => (keptMass D (α n) (β n) M -
      (D.data.o.asTest.variance:ℝ) / (2*Real.pi) * g (α n) (strength (α n) (β n))) /
      (2-α n + g (α n) (strength (α n) (β n)))) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (M^(2-α n))^2) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=M)).rpow (tau_limit h)
      (Or.inl (zero_lt_one.trans_le hM).ne')
    simpa only [Real.rpow_zero,one_pow] using ht.pow 2
  have h₁ := hp.mul (integral_limit D hM ha hb hβ h hg)
  have h₂ := (share_small ha hb hβ (by
    simpa only [sub_self] using hp.sub_const 1 :
    Tendsto (fun n => (M^(2-α n))^2 - 1) atTop (𝓝 0))).const_mul
    (2 * (D.data.o.asTest.variance:ℝ))
  have hv := (h₁.add h₂).div_const (4*Real.pi)
  rw [mul_zero,mul_zero,zero_add,zero_div] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  have he := formula D (ha n) (hb n) (hβ n) hM false
  simp only [EnergyChange.amount,Bool.false_eq_true,↓reduceIte] at he
  simp only [he,share]
  have ht := add_pos (sub_pos.mpr (hb n)) (g_pos (hb n) (strength_pos (ha n) (hβ n)))
  field_simp
  ring

end NonlinearEW.Sharp.Expansion
