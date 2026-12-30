import NonlinearEW.Heat
import StablePAM.LargeMarks.LargeFirstHeat

/-!
# The heat-kernel pole in dimension two

The kernel with one fixed spatial endpoint is integrable to each power
strictly below two. Its squared integral is not used.
-/
open MeasureTheory ProbabilityTheory Filter StablePAM Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW

def pin (t : ℝ) (x : Space 2) (q : SpaceTime 2) : ℝ :=
  if q.1 ∈ Ioo 0 t then density (t-q.1) x q.2 else 0

theorem pin_nn (t : ℝ) (x : Space 2) (q : SpaceTime 2) : 0 ≤ pin t x q := by
  unfold pin
  split
  · exact density_nn _ _ _
  · exact le_rfl

theorem measurable_pin (t : ℝ) (x : Space 2) : Measurable (pin t x) := by
  have hm := (measurable_density (d := 2)).comp
    (show Measurable (fun q : SpaceTime 2 => (t-q.1,x,q.2)) by fun_prop)
  simp only [Function.comp_def] at hm
  exact Measurable.ite (measurable_fst measurableSet_Ioo) hm measurable_const

theorem planar_power {p t : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (ht : 0 < t) (x : Space 2) :
    (∫⁻ q, ENNReal.ofReal (pin t x q ^ p)) =
      ENNReal.ofReal (heatChaosHp 2 p * t^(2-p) / (2-p)) := by
  have hg : heatChaosGamma 2 p = 2-p := by
    unfold heatChaosGamma
    push_cast
    ring
  have he := lintegral_heat_pow_flat hp (show 0 < heatChaosGamma 2 p by rw [hg]; linarith) ht.le x
  rw [hg] at he
  change (∫⁻ q, ENNReal.ofReal (pin t x q ^ p) ∂((volume : Measure ℝ).prod volume)) = _
  rw [lintegral_prod _ ((measurable_pin t x).pow_const p).ennreal_ofReal.aemeasurable, ← he,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr (fun s => ?_)
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs]
    refine lintegral_congr (fun y => ?_)
    rw [pin, ite_eq_left hs, density, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (by rw [heat_eq]; exact ENNReal.ofReal_ne_top)]
  · rw [indicator_of_notMem hs]
    have hv (y : Space 2) : pin t x (s,y) = 0 := ite_eq_right hs
    simp_rw [hv, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
    simp

theorem pin_integrable_pow {p t : ℝ} (hp : 0 < p) (hp2 : p < 2) (ht : 0 < t)
    (x : Space 2) : Integrable (fun q => pin t x q ^ p) := by
  refine ⟨((measurable_pin t x).pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [fun q => Real.eNorm_eq_ofReal (Real.rpow_nonneg (pin_nn t x q) p)]
  rw [planar_power hp hp2 ht x]
  exact ENNReal.ofReal_lt_top

theorem pin_integrable {t : ℝ} (ht : 0 < t) (x : Space 2) : Integrable (pin t x) := by
  simpa only [Real.rpow_one] using pin_integrable_pow zero_lt_one (by norm_num) ht x

theorem pin_power {p t : ℝ} (hp : 0 < p) (hp2 : p < 2) (ht : 0 < t) (x : Space 2) :
    (∫ q, pin t x q ^ p) = heatChaosHp 2 p * t^(2-p) / (2-p) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun q => Real.rpow_nonneg (pin_nn t x q) p))
    (pin_integrable_pow hp hp2 ht x).aestronglyMeasurable,
    planar_power hp hp2 ht x, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (heatChaosHp_pos hp).le (Real.rpow_nonneg ht.le _))
    (sub_nonneg.mpr hp2.le)

theorem Hp_plane : heatChaosHp 2 2 = 1 / (4 * Real.pi) := by
  unfold heatChaosHp
  norm_num [Real.rpow_neg_one, mul_inv_rev]
  ring

theorem tendsto_Hp_plane {α : ℕ → ℝ} (h : Tendsto α atTop (𝓝 2)) :
    Tendsto (fun n => heatChaosHp 2 (α n)) atTop (𝓝 (1 / (4 * Real.pi))) := by
  rw [← Hp_plane]
  unfold heatChaosHp
  apply Tendsto.mul
  · exact h.rpow tendsto_const_nhds (Or.inl (by norm_num))
  · exact tendsto_const_nhds.rpow (((h.sub_const 1).const_mul (-(↑(2:ℕ):ℝ))).div_const 2)
      (Or.inl (by positivity))

def pinVariance : ℝ≥0 := ⟨1 / (4 * Real.pi), by positivity⟩

theorem tendsto_pin_variance {α : ℕ → ℝ} (ha : ∀ n, 1 < α n) (hb : ∀ n, α n < 2)
    (h : Tendsto α atTop (𝓝 2)) {t : ℝ} (ht : 0 < t) (x : Space 2) :
    Tendsto (fun n => (2 - α n) * ∫ q, pin t x q ^ α n) atTop (𝓝 (pinVariance : ℝ)) := by
  have ht' : Tendsto (fun n => t^(2 - α n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := t) (f := atTop (α := ℕ))).rpow
      (h.const_sub 2) (Or.inl ht.ne')
  have hm := (tendsto_Hp_plane h).mul ht'
  rw [mul_one] at hm
  apply hm.congr'
  refine Eventually.of_forall (fun n => ?_)
  dsimp only
  rw [pin_power (zero_lt_one.trans (ha n)) (hb n) ht x]
  have hn := (sub_pos.mpr (hb n)).ne'
  field_simp

end NonlinearEW
