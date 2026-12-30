import NonlinearEW.HilbertResidual
import NonlinearEW.HilbertDeleteRate
import NonlinearEW.LinearRate

/-!
# Vanishing normalized nonlinear Hilbert remainder

The estimate is uniform in the lower mark level. It uses the same
midpoint power and mark adjustment as the scalar comparison and holds
for any fixed Hilbert L¹ ∩ L² kernel.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
open NonlinearEW.White
namespace Input

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a p T e : ℝ}
  {w : ℝ → ℝ≥0∞} {u : SpaceTime 2 → Env → ℝ} {B : ℝ≥0∞}
  (F : Input 2 H)
open NonlinearEW.Sobolev.High

def remainder (N : Kernel Ω Profile.Z) (α β a T : ℝ) (ω : Ω) :=
  (F.residualJump α β a T).compensated (intensity 2 α) (N ω)

omit [CompleteSpace H] in
lemma remainder_meas (α β a T : ℝ) : Measurable (F.remainder N α β a T) :=
  (F.residualJump α β a T).measurable

def remainderPower (α β p T : ℝ) :=
  4 * (smallMoment α β p * (F.energy * (cost α β p T * 4)))

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma remainderPower_nn (hα : 1 < α) (hβ : 0 ≤ β) (hp : α < p) (hp₂ : p < 2) (ht : 0 ≤ T) :
    0 ≤ F.remainderPower α β p T := by
  unfold remainderPower
  positivity [F.energy_nn,small_nn hα hβ hp,cost_nn hα hβ hp hp₂ ht]

lemma remainder_moment (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β)
    (hp : α < p) (hp₂ : p < 2) (hc : cost α β p T ≤ 1/4) (ht : 0 ≤ T) :
    (∫⁻ ω, ‖F.remainder N α β a T ω‖ₑ^p ∂P) ≤ ENNReal.ofReal (F.remainderPower α β p T) := by
  have hi := F.residual_int hN hα hβ ha ha₁ T
  have h := (F.residualJump α β a T).moment (meckeOn_of_satisfiesMecke hN _) hi
    (hα.trans hp) hp₂
  have he := F.multiply_energy (P:=P) (N:=N) (T:=T) (B:=ENNReal.ofReal (cost α β p T)*4)
    (measurable_weight β a (cutHeight β)) (Profile.flat.residual_meas α β a)
    (Profile.flat.residual_pred α β a) (hα.trans hp).le hp₂.le (by finiteness)
    (fun r hr hrT => by
      have hb := centered_power Profile.flat hN hα hβ ha ha₁ hp hp₂ hc r hr hrT
      have hm : Profile.flat.size = 1 := rfl
      rw [hm,ENNReal.ofReal_one,ENNReal.one_rpow,mul_one] at hb
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hb
      filter_upwards [Profile.flat.residual_ae hN β a r] with ω hω
      rw [hω]) α
  refine h.trans ((mul_le_mul_right he _).trans ?_)
  rw [remainderPower, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (small_nn hα hβ hp), ENNReal.ofReal_mul F.energy_nn,
    ENNReal.ofReal_mul (cost_nn hα hβ hp hp₂ ht), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (mul_le_mul_left
    (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha.le hp) _) _

def remainderCost (α β T : ℝ) :=
  (F.remainderPower α β (mid α) T / (fluctScale α β)^(mid α))^(1/mid α)

lemma remainder_bound (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (ha : 0 < a) (ha₁ : a ≤ cutHeight β)
    (hc : cost α β (mid α) T ≤ 1/4) (ht : 0 ≤ T) :
    (∫⁻ ω, ‖(fluctScale α β)⁻¹ • F.remainder N α β a T ω‖ₑ ∂P) ≤
      ENNReal.ofReal (F.remainderCost α β T) := by
  have hp := hα.trans (mid_left h₂)
  have hp₀ := zero_lt_one.trans hp
  have hA := fluctScale_pos hα h₂ hβ
  have hh := lintegral_rpow_le_rpow_lintegral_mul (μ:=P)
    (measurable_const (a:=(fluctScale α β)⁻¹) |>.smul
      (F.remainder_meas (N:=N) α β a T)).eNorm zero_lt_one hp
  simp only [ENNReal.rpow_one,measure_univ,ENNReal.one_rpow,mul_one] at hh
  have hi := F.remainder_moment hN hα hβ.le ha ha₁ (mid_left h₂) (mid_right h₂) hc ht
  have hn := F.remainderPower_nn hα hβ.le (mid_left h₂) (mid_right h₂) ht
  apply hh.trans
  rw [remainderCost,← ENNReal.ofReal_rpow_of_nonneg
    (div_nonneg hn (Real.rpow_nonneg hA.le _)) (one_div_nonneg.mpr hp₀.le)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp₀.le)
  change (∫⁻ ω, ‖(fluctScale α β)⁻¹ • F.remainder N α β a T ω‖ₑ^mid α ∂P) ≤ _
  simp_rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp₀.le eNorm_ne_top).ne,
    Real.eNorm_eq_ofReal (inv_pos.mpr hA).le,
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr hA).le hp₀.le,
    Real.inv_rpow hA.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hA _),
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hA _),ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right hi _

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
lemma remainderCost_eq (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (h₁ : β ≤ 1) (T : ℝ) :
    F.remainderCost α β T = (32 * F.energy * factor α T *
      ((g α (strength α β)) ^ (1 - (2-α)/(2*α)) * (correction α) ^ (1/2:ℝ)))^(1/mid α) := by
  rw [remainderCost,remainderPower,small_eq hβ h₁,cost_eq hβ h₁,
    show mid α - α = (2-α)/2 by unfold mid; ring,← Data.markAdjustment hα h₂ (strength_pos hα hβ)]
  change (_ / scale α (strength α β)^mid α)^(1/mid α) = _
  rw [div_div_eq_mul_div]
  congr 1
  ring

section Limits

variable {α β : ℕ → ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem remainderCost_limit (ha : ∀ n, 1 < α n) (h₂ : ∀ n, α n < 2) (hβ : ∀ n, 0 < β n)
    (h : Tendsto α atTop (𝓝 2)) (ht : 0 < T)
    (hg : Tendsto (fun n => g (α n) (strength (α n) (β n))) atTop (𝓝 0)) :
    Tendsto (fun n => F.remainderCost (α n) (β n) T) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => mid (α n)) atTop (𝓝 (2:ℝ)) := by
    simpa [mid,show ((2:ℝ)+2)/2 = 2 by norm_num] using (h.add_const 2).div_const 2
  have hE := ((h.const_sub 2).div (h.const_mul 2) (by norm_num)).const_sub 1
  have hh := hg.rpow hE (Or.inr (by norm_num))
  have hadj := (correction_limit h₂ h).rpow (tendsto_const_nhds (x:=(1:ℝ)/2))
    (Or.inl (by norm_num))
  have hr := (((factor_limit h ht).const_mul (32 * F.energy)).mul (hh.mul hadj)).rpow
    ((tendsto_const_nhds (x:=(1:ℝ))).div hm (by norm_num)) (Or.inr (by norm_num))
  rw [sub_self,zero_div,sub_zero,Real.rpow_one,zero_mul,mul_zero,
    Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] at hr
  apply hr.congr'
  filter_upwards [beta_small ha (strength_limit h₂ h hg)] with n hn
  exact (F.remainderCost_eq (ha n) (h₂ n) (hβ n) hn T).symm

end Limits
end Input
end NonlinearEW.Hilbert
