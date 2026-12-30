import NonlinearEW.PositiveBridgeChoice
import NonlinearEW.PositiveChainSeries

/-! # The square-energy series for two fixed endpoints -/
open MeasureTheory Function Finset Real Set Filter
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem bridge_energy_le {α t : ℝ} (ha : α < 2) (ht : 0 < t) (κ M : ℝ) (n : ℕ) :
    energy .bridge n α κ M t ≤ ∑ j ∈ range (n+1),
      heatUnit ^ n * ∫⁻ u, blockMass n n α κ M (twoBlocks n j)
        (eraseRow j (lengths n t u)) ∂times n t := by
  have hm (j : ℕ) := measurable_blockMass n n α κ M
    (I := twoBlocks n j) (by unfold uncurry; fun_prop)
  have hme (j : ℕ) : Measurable (fun u => heatUnit ^ n *
      blockMass n n α κ M (twoBlocks n j) (eraseRow j (lengths n t u))) := by fun_prop
  have hme' (j : ℕ) : Measurable (fun u =>
      blockMass n n α κ M (twoBlocks n j) (eraseRow j (lengths n t u))) := by fun_prop
  simp_rw [← lintegral_const_mul _ (hme' _)]
  rw [← lintegral_finsetSum _ (fun j _ => hme j),energy]
  refine lintegral_mono_ae ?_
  filter_upwards [times_ae n t] with u hu
  let H (j : ℕ) (v : Row) := reciprocal n (eraseRow j (lengths n t u)) * physical n v *
    (∫⁻ E, twoBlocks n j (heightRow (2-α) (eraseRow j (lengths n t u)) E)
      (verticalRow (2-α) M v) ∂rowLaw marks n)
  have hH (j : ℕ) : Measurable (H j) := by unfold H; fun_prop
  have he (j : ℕ) : heatUnit ^ n *
      blockMass n n α κ M (twoBlocks n j) (eraseRow j (lengths n t u)) =
      ∫⁻ v, heatUnit ^ n * H j v ∂rowLaw (sizes α (κ*(2-α)^2) M) n :=
    (lintegral_const_mul _ (hH j)).symm
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun j _ => show Measurable (fun v => heatUnit ^ n * H j v)
    from measurable_const.mul (hH j))]
  refine lintegral_mono fun v => (mul_le_mul' le_rfl
    (bridge_chi (sub_nonneg.mpr ha.le) ht M hu v)).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  unfold H
  rw [mul_mul_mul_comm,shape_cancel (Nat.le_of_lt_succ (mem_range.mp hj)) ht hu]
  ring

theorem bridge_energy {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) :
    energy .bridge n α κ M t ≤ ∑ j ∈ range (n+1),
      (ENNReal.ofReal (zParam κ M (2-α)) ^ j * augmentedFixed (ENNReal.ofReal (T*(2-α))) j) *
      (ENNReal.ofReal (zParam κ M (2-α)) ^ (n-j) * augmentedFixed (ENNReal.ofReal (T*(2-α))) (n-j)) := by
  refine (bridge_energy_le ha ht κ M n).trans (sum_le_sum fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hI : Measurable (uncurry (twoBlocks n j)) := by unfold uncurry; fun_prop
  refine (mul_le_mul' le_rfl ((erase_clock_le hj' htT
    (measurable_blockMass _ _ _ _ _ hI)).trans (blockMass_bound ha hk hM T n n hI))).trans
      (le_of_eq ?_)
  rw [twoBlocks_integral hj',mul_mul_mul_comm (ENNReal.ofReal (zParam _ _ _) ^ j),
    ← pow_add,Nat.add_sub_of_le hj',← physical_constant (sub_pos.mpr ha) hk hM,mul_pow,mul_pow]
  ring

theorem convolution_bound {f g h : ℕ → ℝ≥0∞}
    (hf : ∀ n, f n ≤ ∑ j ∈ range (n+1), g j * h (n-j)) :
    (∑' n, f n) ≤ (∑' n, g n) * (∑' n, h n) := by
  rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
  refine iSup_le fun n => ?_
  refine (sum_le_sum (fun k _ => hf k)).trans ((triangle_le_square n
    (fun i j => g i * h j)).trans ?_)
  simp_rw [← mul_sum,← sum_mul]
  exact mul_le_mul' (sum_le_tsum _) (sum_le_tsum _)

theorem bridge_series_bound {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : 0 < t) (htT : t ≤ T) (hz : zParam κ M (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ M (2-α)) < 1) :
    (∑' n, energy .bridge n α κ M t) ≤
      ENNReal.ofReal ((enlargedU (zParam κ M (2-α)) (T*(2-α))) ^ 2) := by
  have h := augmentedFixed_tsum hz (mul_nonneg (ht.le.trans htT) (sub_nonneg.mpr ha.le)) hr
  have he : 0 ≤ enlargedU (zParam κ M (2-α)) (T*(2-α)) :=
    div_nonneg (U_pos _).le (sub_pos.mpr hr).le
  rw [ENNReal.ofReal_pow he,pow_two]
  exact (convolution_bound (bridge_energy ha hk hM ht htT)).trans (mul_le_mul' h h)

end NonlinearEW.Positive
