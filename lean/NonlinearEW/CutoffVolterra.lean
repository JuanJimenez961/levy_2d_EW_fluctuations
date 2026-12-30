import NonlinearEW.CutoffDifference

/-!
# Uniform lower-cutoff estimates on the whole time axis

A single exponential weight works for both fields and their difference.
The constant accommodates the full mark moment up to L, and the coefficient
of b^(p-α) for the part below b. No smallness of the coupling is needed.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N]
  {α β a b L p T : ℝ}

namespace Cutoff

/-- The two mark integrals are bounded by `cap` and `cap * b^(p-α)`. -/
def cap (α β L p : ℝ) := α * β^p / (p-α) * (1 + L^(p-α))

def rate (α β L p : ℝ) := momentRate 2 (p-1) (32 * cap α β L p)

def envelope (α β L p : ℝ) (q : SpaceTime 2) :=
  ENNReal.ofReal (2 * Real.exp (rate α β L p * q.1))

lemma planar (hp2 : p < 2) : (↑(2 : ℕ) : ℝ) * (p-1)/2 < 1 := by
  norm_num
  linarith

lemma cap_nonneg (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) :
    0 ≤ cap α β L p := by
  unfold cap
  positivity [zero_lt_one.trans hα, sub_pos.mpr hp]

lemma rate_pos (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) (hp2 : p < 2) :
    0 < rate α β L p :=
  momentRate_pos (mul_nonneg (by norm_num) (cap_nonneg hα hβ hL hp)) (planar hp2)

lemma mark_bound (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hp : α < p) :
    (∫⁻ z, weight β a L z^p ∂levyMeasure α) ≤ ENNReal.ofReal (cap α β L p) := by
  refine (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity [zero_lt_one.trans hα,sub_pos.mpr hp])

lemma mark_error (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hp : α < p) :
    (∫⁻ z, weight β a b z^p ∂levyMeasure α) ≤ ENNReal.ofReal (cap α β L p * b^(p-α)) := by
  refine (lintegral_weight_rpow_le (zero_lt_one.trans hα).le hβ ha hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity [zero_lt_one.trans hα,sub_pos.mpr hp])
      (le_add_of_nonneg_right (Real.rpow_nonneg hL _))) (Real.rpow_nonneg hb _)

lemma contract (hα : 1 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hp : α < p) (hp2 : p < 2) :
    4 * cap α β L p * heatMomentCost 2 p (rate α β L p) ≤ 1/4 := by
  have hK := cap_nonneg hα hβ hL hp
  have h := momentRate_spec (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hK) (planar hp2)
  unfold heatMomentCost rate
  linarith

lemma convolution_bound {D : SpaceTime 2 → ℝ≥0∞} {k : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hr : 0 < rate α β L p)
    (h : ∀ u : SpaceTime 2, 0 ≤ u.1 → D u ≤ ENNReal.ofReal k * envelope α β L p u)
    (q : SpaceTime 2) :
    convolution p D q ≤ ENNReal.ofReal k *
      (ENNReal.ofReal (heatMomentCost 2 p (rate α β L p)) * envelope α β L p q) := by
  have hw := flat_heatMomentConvolution hp (planar hp2) hr q
  simp only [heatMomentEnvelope, sub_zero, ENNReal.one_rpow, mul_one] at hw
  refine le_trans ?_ (mul_le_mul' le_rfl hw)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y =>
    (mul_le_mul' le_rfl (h (s,y) hs.1.le)).trans_eq (mul_left_comm _ _ _)

attribute [local irreducible] sol

/-- Uniform finite p-moments, retaining the dependence on the initial profile. -/
theorem moment_bound (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (hb : 0 < b) (hbL : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    moment N P p (field m α β b L) q ≤ ENNReal.ofReal (m.size^p) * envelope α β L p q := by
  have hp0 := zero_lt_one.trans (hα.trans hp)
  have hL := hb.le.trans hbL
  have hK := cap_nonneg hα hβ hL hp
  have hm := (mark_bound hα hβ hb.le hp).trans
    (ENNReal.ofReal_le_ofReal (show cap α β L p ≤ 32 * cap α β L p by linarith))
  have hraw := lintegral_sol_heat_rpow_le hN (measurable_weight β b L)
    (mass_nonneg hα hβ hb hbL) (lintegral_weight hα hβ hb hbL)
    (θ:=p-1) (by linarith) (by linarith) (planar hp2)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) hK)
    (by simpa only [show 1+(p-1)=p by ring] using hm) q hq
  rw [show 1+(p-1)=p by ring] at hraw
  refine le_trans ?_ (mul_le_mul' le_rfl hraw)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_rpow_of_nonneg m.nn hp0.le]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_finitize_eq hN] with ω he
  simp only [field,profileVersion,he,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_toReal_le.trans (m.sol_dom _ _ _ _ hq))
    hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)

omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma crude_difference {U V : SpaceTime 2 → Env → ℝ} (hU : Measurable (uncurry U))
    (hp : 1 < p) (hp2 : p < 2) (q : SpaceTime 2) :
    moment N P p (U-V) q ≤ 2 * (moment N P p U q + moment N P p V q) := by
  have hm : Measurable (fun ω => U q (N ω)) :=
    hU.comp (measurable_const.prodMk N.measurable)
  unfold moment
  rw [← lintegral_add_left (hm.eNorm.pow_const p), ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono
  intro ω
  simpa only [Pi.sub_apply, sub_eq_add_neg, eNorm_neg] using
    sub_power_bound (U q (N ω)) (-V q (N ω)) hp.le hp2.le

/-- A weighted Volterra iteration, with the inhomogeneous term coming solely
from the new marks. The contraction on the p-th powers costs at most 1/4. -/
theorem cauchy (m : Profile) (hN : SatisfiesMecke N P (intensity 2 α))
    (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ L)
    (hp : α < p) (hp2 : p < 2) (q : SpaceTime 2) (hq : 0 ≤ q.1) :
    moment N P p (field m α β a L - field m α β b L) q ≤
      ENNReal.ofReal (m.size^p * b^(p-α)) * envelope α β L p q := by
  let U := field m α β a L
  let D := moment N P p (U - field m α β b L)
  let W := envelope α β L p
  let K := cap α β L p
  let r := rate α β L p
  let A := heatMomentCost 2 p r
  let M := m.size^p
  let ε := b^(p-α)
  have hb0 := ha.trans_le hab
  have hL := hb0.le.trans hb
  have hK : 0 ≤ K := cap_nonneg hα hβ hL hp
  have hr : 0 < r := rate_pos hα hβ hL hp hp2
  have hA : 0 ≤ A := by
    unfold A heatMomentCost
    positivity [Real.Gamma_pos_of_pos (sub_pos.mpr (planar hp2))]
  have hM : 0 ≤ M := Real.rpow_nonneg m.nn _
  have hε : 0 ≤ ε := Real.rpow_nonneg hb0.le _
  have hU := moment_bound m hN hα hβ ha (hab.trans hb) hp hp2
  have hV := moment_bound m hN hα hβ hb0 hb hp hp2
  have hinit (u : SpaceTime 2) (hu : 0 ≤ u.1) : D u ≤ ENNReal.ofReal (4*M) * W u := by
    refine ((crude_difference (field_meas m) (hα.trans hp) hp2 u).trans
      (mul_le_mul' le_rfl (add_le_add (hU u hu) (hV u hu)))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    dsimp only [M,W]
    ring
  have hstep (k : ℝ) (hk : 0 ≤ k)
      (h : ∀ u : SpaceTime 2, 0 ≤ u.1 → D u ≤ ENNReal.ofReal k * W u)
      (u : SpaceTime 2) (hu : 0 ≤ u.1) :
      D u ≤ ENNReal.ofReal (M*ε/2+k/2) * W u := by
    have h₁ := convolution_bound (hα.trans hp) hp2 hr h u
    have h₂ := convolution_bound (hα.trans hp) hp2 hr hU u
    have h₃ := mark_bound (L:=L) hα hβ hb0.le hp
    have h₄ := mark_error hα hβ ha.le hb0.le hL hp
    refine (difference_step m hN hα hβ ha hab hb (hα.trans hp) hp2 u hu).trans
      ((mul_le_mul' le_rfl (add_le_add (mul_le_mul' h₃ h₁) (mul_le_mul' h₄ h₂))).trans ?_)
    change 4 * (ENNReal.ofReal K * (ENNReal.ofReal k * (ENNReal.ofReal A * W u)) +
      ENNReal.ofReal (K*ε) * (ENNReal.ofReal M * (ENNReal.ofReal A * W u))) ≤ _
    calc
      _ = ENNReal.ofReal (4*K*A*(k+M*ε)) * W u := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by positivity : 0 ≤ 4*K*A),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 4*K), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_add hk (mul_nonneg hM hε), ENNReal.ofReal_mul hM]
        ring
      _ ≤ _ := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hc : 4*K*A ≤ 1/4 := contract hα hβ hL hp hp2
        linarith [mul_le_mul_of_nonneg_right hc (add_nonneg hk (mul_nonneg hM hε)),mul_nonneg hM hε]
  have he := le_of_weighted_iteration (S := {u : SpaceTime 2 | 0 ≤ u.1}) D W
    (b := M*ε/2) (by positivity) (by positivity) hinit hstep q hq ENNReal.ofReal_ne_top
  rw [show 2*(M*ε/2)=M*ε by ring] at he
  exact he

end Cutoff
end NonlinearEW.White
