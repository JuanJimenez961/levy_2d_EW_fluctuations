import NonlinearEW.PositiveChainMass

/-!
# Square-energy series for one fixed endpoint and for free observations
-/
open MeasureTheory Set Real Finset Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem point_energy_eq {α : ℝ} (ha : α < 2) (κ M t : ℝ) (n : ℕ) :
    energy .point n α κ M t =
      heatUnit ^ n * ∫⁻ u, blockMass n n α κ M (pointIndicator n)
        (eraseRow n (lengths n t u)) ∂times n t := by
  have hm := measurable_blockMass n n α κ M
    (I := pointIndicator n) (by unfold uncurry; fun_prop)
  rw [energy,← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [blockMass,← lintegral_const_mul _ (by fun_prop),reciprocal_erase_last]
  refine lintegral_congr fun v => ?_
  rw [shape,point_chi (sub_nonneg.mpr ha.le)]
  ring

theorem free_energy_eq (α κ M t : ℝ) (n : ℕ) :
    energy .free (n+1) α κ M t =
      heatUnit ^ n * ∫⁻ u, blockMass (n+1) n α κ M (freeIndicator n)
        (eraseRow n (rest (lengths (n+1) t u))) ∂times (n+1) t := by
  have hm := measurable_blockMass (n+1) n α κ M
    (I := freeIndicator n) (by unfold uncurry; fun_prop)
  rw [energy,← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [blockMass,← lintegral_const_mul _ (by fun_prop),reciprocal_erase_last]
  refine lintegral_congr fun v => ?_
  rw [shape,free_chi,Nat.add_sub_cancel]
  ring

theorem point_energy {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : t ≤ T) (n : ℕ) :
    energy .point n α κ M t ≤ ENNReal.ofReal (zParam κ M (2-α)) ^ n *
      augmentedFixed (ENNReal.ofReal (T*(2-α))) n := by
  have hI : Measurable (uncurry (pointIndicator n)) := by unfold uncurry; fun_prop
  rw [point_energy_eq ha]
  refine (mul_le_mul' le_rfl ((erase_clock_le (le_refl n) ht
    (measurable_blockMass _ _ _ _ _ hI)).trans (blockMass_bound ha hk hM T n n hI))).trans
      (le_of_eq ?_)
  rw [pointIndicator_integral,← physical_constant (sub_pos.mpr ha) hk hM,mul_pow,mul_pow]
  ring

theorem free_energy {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : t ≤ T) (n : ℕ) :
    energy .free (n+1) α κ M t ≤ ENNReal.ofReal T * ENNReal.ofReal (4*π*(2-α)) *
      (ENNReal.ofReal (zParam κ M (2-α)) ^ (n+1) * augmentedFree (ENNReal.ofReal (T*(2-α))) n) := by
  have hI : Measurable (uncurry (freeIndicator n)) := by unfold uncurry; fun_prop
  rw [free_energy_eq]
  refine (mul_le_mul' le_rfl ((free_clock_le n ht
    (measurable_blockMass _ _ _ _ _ hI)).trans (mul_le_mul' le_rfl
      (blockMass_bound ha hk hM T (n+1) n hI)))).trans (le_of_eq ?_)
  rw [freeIndicator_integral,pow_succ (ENNReal.ofReal (κ * _ * _)),
    pow_succ (ENNReal.ofReal (zParam _ _ _))]
  have he := congrArg (· ^ n) (physical_constant (sub_pos.mpr ha) hk hM)
  rw [mul_pow,mul_pow] at he
  rw [← he,free_constant (sub_pos.mpr ha)]
  ring

theorem point_series_bound {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : t ≤ T) (hT : 0 ≤ T) (hz : zParam κ M (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ M (2-α)) < 1) :
    (∑' n, energy .point n α κ M t) ≤
      ENNReal.ofReal (enlargedU (zParam κ M (2-α)) (T*(2-α))) :=
  by
    refine le_trans ?_ (augmentedFixed_tsum hz (mul_nonneg hT (sub_nonneg.mpr ha.le)) hr)
    apply tsum_le_tsum
    exact fun n => point_energy ha hk hM ht n

theorem free_series_bound {α κ M t T : ℝ} (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M)
    (ht : t ≤ T) (hT : 0 ≤ T) (hz : zParam κ M (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ M (2-α)) < 1) :
    (∑' n, energy .free (n+1) α κ M t) ≤
      ENNReal.ofReal (T * (4*π*(2-α)) * enlargedC (zParam κ M (2-α)) (T*(2-α))) := by
  have hτ := sub_pos.mpr ha
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hT]
  refine le_trans ?_ (mul_le_mul' le_rfl (augmentedFree_tsum hz (mul_nonneg hT hτ.le) hr))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => free_energy ha hk hM ht n

end NonlinearEW.Positive
