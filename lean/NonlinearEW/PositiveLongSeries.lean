import NonlinearEW.PositiveLongLengths
import NonlinearEW.PositiveBridgeSeries
import NonlinearEW.PositiveUniform

/-! # Long spans in the point series -/
open MeasureTheory Function Finset Real Set
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

def longEnergy (n : ℕ) (α κ M t r : ℝ) :=
  ∫⁻ u in {u | oldVisit n t r u},
    ∫⁻ v, shape .point n t u * physical n v * ENNReal.ofReal (chi .point n (2-α) M t u v)
      ∂rowLaw (sizes α (κ*(2-α)^2) M) n ∂times n t

theorem long_energy_eq {α : ℝ} (ha : α < 2) (κ M t r : ℝ) (n : ℕ) :
    longEnergy n α κ M t r = heatUnit ^ n * ∫⁻ u in {u | oldVisit n t r u},
      blockMass n n α κ M (pointIndicator n) (eraseRow n (lengths n t u)) ∂times n t := by
  have hm := measurable_blockMass n n α κ M
    (I := pointIndicator n) (by unfold uncurry; fun_prop)
  rw [longEnergy,← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [blockMass,← lintegral_const_mul _ (by fun_prop),reciprocal_erase_last]
  refine lintegral_congr fun v => ?_
  rw [shape,point_chi (sub_nonneg.mpr ha.le)]
  ring

theorem long_charge_bound {α r t T : ℝ} (ha : α < 2) (hr : 0 < r) (hrt : r ≤ t)
    (ht : t ≤ T) (κ M : ℝ) (n : ℕ) :
    longEnergy (n+1) α κ M t r ≤ ∑ j ∈ range (n+1),
      heatUnit ^ (n+1) * (ENNReal.ofReal (1+log (T/r)) *
        ∫⁻ δ, blockMass (n+1) n α κ M (cutBlocks n j) δ ∂box n T) := by
  let δ (u : Row) := eraseRow (n+1) (lengths (n+1) t u)
  let F (j : ℕ) := blockMass (n+1) n α κ M (cutBlocks n j)
  let H (j : ℕ) (p : Row) := charge r (p j) * ENNReal.ofReal (p j)⁻¹ * F j (eraseRow j p)
  have hF (j : ℕ) : Measurable (F j) :=
    measurable_blockMass _ _ _ _ _ (by unfold uncurry; fun_prop)
  have hH (j : ℕ) : Measurable (H j) := by unfold H; fun_prop
  have hd : Measurable δ := by unfold δ; fun_prop
  have hm (j : ℕ) : Measurable fun u => H j (δ u) := (hH j).comp hd
  rw [long_energy_eq ha,← mul_sum]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ u, ∑ j ∈ range (n+1), H j (δ u) ∂times (n+1) t := by
      rw [← lintegral_indicator (measurable_oldVisit _ _ _)]
      refine lintegral_mono_ae ?_
      filter_upwards [times_ae (n+1) t] with u hu
      by_cases hv : oldVisit (n+1) t r u
      · rw [Set.indicator_of_mem hv]
        refine le_trans (le_mul_of_one_le_left bot_le (oldVisit_charge hr (hr.trans_le hrt) hu hv)) ?_
        rw [sum_mul]
        refine sum_le_sum fun j hj => ?_
        unfold H F δ
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (cut_mass ha κ M (Nat.le_of_lt_succ (mem_range.mp hj)) _)
      · rw [Set.indicator_of_notMem hv]
        exact bot_le
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (fun j _ => hm j)]
      refine sum_le_sum fun j hj => ?_
      exact (erase_clock_le (le_refl (n+1)) ht (hH j)).trans_eq
        (charge_box (Nat.le_of_lt_succ (mem_range.mp hj)) hr (hrt.trans ht) (hF j))

theorem long_factor {τ κ M : ℝ} (hτ : 0 < τ) (hk : 0 ≤ κ) (hM : 0 < M) (n : ℕ) :
    heatUnit ^ (n+1) * ENNReal.ofReal (κ * τ * M ^ τ) ^ (n+1) * ENNReal.ofReal τ⁻¹ ^ n =
      ENNReal.ofReal τ * ENNReal.ofReal (zParam κ M τ) ^ (n+1) := by
  have he : ENNReal.ofReal τ * ENNReal.ofReal τ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hτ.le,mul_inv_cancel₀ hτ.ne',ENNReal.ofReal_one]
  rw [← physical_constant hτ hk hM,mul_pow,mul_pow,pow_succ (ENNReal.ofReal τ⁻¹)]
  conv_lhs => rw [← one_mul (heatUnit ^ (n+1)),← he]
  ring

theorem long_energy {α κ M r t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T) (n : ℕ) :
    longEnergy (n+1) α κ M t r ≤ ∑ j ∈ range (n+1),
      (ENNReal.ofReal (2-α) * ENNReal.ofReal (1+log (T/r)) *
        (ENNReal.ofReal (zParam κ M (2-α)) ^ j * augmentedFixed (ENNReal.ofReal (T*(2-α))) j)) *
      (ENNReal.ofReal (zParam κ M (2-α)) ^ (n-j+1) * augmentedFree (ENNReal.ofReal (T*(2-α))) (n-j)) := by
  refine (long_charge_bound ha hr hrt ht κ M n).trans (sum_le_sum fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hI : Measurable (uncurry (cutBlocks n j)) := by unfold uncurry; fun_prop
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (blockMass_bound ha hk hM T (n+1) n hI))).trans (le_of_eq ?_)
  rw [cutBlocks_integral hj',← mul_assoc,← mul_assoc,← mul_assoc]
  have hl := long_factor (sub_pos.mpr ha) hk hM n
  have he : j + (n-j+1) = n+1 := by omega
  conv_rhs =>
    rw [mul_assoc _ (_ * _) (_ * _),mul_mul_mul_comm (ENNReal.ofReal (zParam _ _ _) ^ j),
      ← pow_add,he]
  calc
    _ = (heatUnit ^ (n+1) * ENNReal.ofReal (κ * (2-α) * M ^ (2-α)) ^ (n+1) *
        ENNReal.ofReal (2-α)⁻¹ ^ n) * ENNReal.ofReal (1+log (T/r)) *
        (augmentedFixed (ENNReal.ofReal (T*(2-α))) j *
          augmentedFree (ENNReal.ofReal (T*(2-α))) (n-j)) := by ring
    _ = _ := by rw [hl]; ring

theorem long_series_bound {α κ M r t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T) (hz : zParam κ M (2-α) ∈ Ioo 0 radius)
    (hd : T*(2-α)*C (zParam κ M (2-α)) < 1) :
    (∑' n, longEnergy (n+1) α κ M t r) ≤
      ENNReal.ofReal ((2-α) * (1+log (T/r)) * enlargedU (zParam κ M (2-α)) (T*(2-α)) *
        enlargedC (zParam κ M (2-α)) (T*(2-α))) := by
  have hlo : 0 ≤ log (T/r) := log_nonneg ((one_le_div hr).mpr (hrt.trans ht))
  have hτ := sub_pos.mpr ha
  have hu := enlargedU_nonneg hd
  have hT := mul_nonneg ((hr.le.trans hrt).trans ht) hτ.le
  refine (convolution_bound (h := fun n => ENNReal.ofReal (zParam κ M (2-α)) ^ (n+1) *
      augmentedFree (ENNReal.ofReal (T*(2-α))) n) (long_energy ha hk hM hr hrt ht)).trans ?_
  rw [ENNReal.tsum_mul_left]
  conv_rhs =>
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hτ.le]
  exact mul_le_mul' (mul_le_mul' le_rfl (augmentedFixed_tsum hz hT hd))
    (augmentedFree_tsum hz hT hd)

end NonlinearEW.Positive
