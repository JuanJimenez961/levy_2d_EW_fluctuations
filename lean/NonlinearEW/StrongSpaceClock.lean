import NonlinearEW.PositiveChainSeries

/-!
# The free-kernel energy series with a weight at the latest time
-/
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Positive

/-- Pinning the terminal point can only remove admissible paths. -/
theorem unpin {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (M t : ℝ) (u v : Row) :
    chi .point n τ M t u v ≤ chi .free n τ M t u v := by
  refine integral_mono (integrable_checkPath _ _ _ _ _ _ _)
    (integrable_checkPath _ _ _ _ _ _ _) fun E => ?_
  let p := coords n τ M (lengths n t u) v E
  change flag (score .point n p) _ ≤ flag (score .free n p) _
  have h : above n 0 p := above_iff.mpr fun _ _ => mul_nonneg hτ (le_max_left _ _)
  by_cases hp : valid (score .point n p) (Finset.range n)
  · have hf : valid (score .free n p) (Finset.range n) :=
      fun J hJ => (hp J hJ).trans (sub_le_self _ (incoming_nonneg h (bits J)))
    rw [flag_one hf]
    exact (flag_mem _ _).2
  · rw [flag_zero hp]
    exact (flag_mem _ _).1

variable {J : ℝ → ℝ≥0∞}

/-- A deterministic spatial mass is left inside the integral in the latest time. -/
def withWeight (n : ℕ) (α κ M t : ℝ) (J : ℝ → ℝ≥0∞) :=
  ∫⁻ u, J (u 0) * ∫⁻ v, shape .free (n+1) t u * physical (n+1) v *
      ENNReal.ofReal (chi .free (n+1) (2-α) M t u v)
    ∂rowLaw (sizes α (κ*(2-α)^2) M) (n+1) ∂times (n+1) t

lemma weighted_clock (n : ℕ) (ht : t ≤ T) {F : Row → ℝ≥0∞} (hF : Measurable F)
    (hJ : Measurable J) :
    (∫⁻ u, J (u 0) * F (eraseRow n (rest (lengths (n+1) t u))) ∂times (n+1) t) ≤
      (∫⁻ s in Ioo 0 t, J s) * ∫⁻ p, F p ∂box n T := by
  rw [times_step _ _ (by fun_prop)]
  simp only [lengths,push_zero,rest_push]
  rw [← lintegral_mul_const _ hJ]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  exact mul_le_mul' le_rfl (erase_clock_le (le_refl n) (hs.2.le.trans ht) hF)

lemma weighted_eq (α κ M t : ℝ) (n : ℕ) (hJ : Measurable J) :
    withWeight n α κ M t J =
      heatUnit ^ n * ∫⁻ u, J (u 0) * blockMass (n+1) n α κ M (freeIndicator n)
        (eraseRow n (rest (lengths (n+1) t u))) ∂times (n+1) t := by
  have hm := measurable_blockMass (n+1) n α κ M
    (I := freeIndicator n) (by unfold uncurry; fun_prop)
  rw [withWeight,← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [mul_left_comm (heatUnit^n)]
  congr 1
  rw [blockMass,← lintegral_const_mul _ (by fun_prop),
    reciprocal_erase_last]
  refine lintegral_congr fun v => ?_
  rw [shape,free_chi,Nat.add_sub_cancel]
  ring



lemma weighted_energy (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (ht : t ≤ T)
    (hJ : Measurable J) (n : ℕ) :
    withWeight n α κ M t J ≤
      (∫⁻ s in Ioo 0 t, J s) * ENNReal.ofReal (4*Real.pi*(2-α)) *
        (ENNReal.ofReal (zParam κ M (2-α)) ^ (n+1) * augmentedFree (ENNReal.ofReal (T*(2-α))) n) := by
  have hI : Measurable (uncurry (freeIndicator n)) := by unfold uncurry; fun_prop
  rw [weighted_eq α κ M t n hJ]
  refine (mul_le_mul' le_rfl ((weighted_clock n ht
    (measurable_blockMass _ _ _ _ _ hI) hJ).trans (mul_le_mul' le_rfl
      (blockMass_bound ha hk hM T (n+1) n hI)))).trans (le_of_eq ?_)
  rw [freeIndicator_integral,pow_succ (ENNReal.ofReal (κ * _ * _)),
    pow_succ (ENNReal.ofReal (zParam _ _ _))]
  have he := congrArg (· ^ n) (physical_constant (sub_pos.mpr ha) hk hM)
  rw [mul_pow,mul_pow] at he
  rw [← he,free_constant (sub_pos.mpr ha)]
  ring

theorem weighted_series (ha : α < 2) (hk : 0 ≤ κ) (hM : 0 < M) (ht : t ≤ T) (hT : 0 ≤ T)
    (hz : zParam κ M (2-α) ∈ Ioo 0 radius) (hr : T*(2-α)*C (zParam κ M (2-α)) < 1)
    (hJ : Measurable J) :
    (∑' n, withWeight n α κ M t J) ≤
      (∫⁻ s in Ioo 0 t, J s) *
        ENNReal.ofReal (4*Real.pi*(2-α) * enlargedC (zParam κ M (2-α)) (T*(2-α))) := by
  have hτ := sub_pos.mpr ha
  rw [ENNReal.ofReal_mul (by positivity),←mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl (augmentedFree_tsum hz (mul_nonneg hT hτ.le) hr))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => weighted_energy ha hk hM ht hJ n


end NonlinearEW.StrongSpace
