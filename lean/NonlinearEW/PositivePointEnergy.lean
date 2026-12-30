import NonlinearEW.PositiveHalfHeat
import NonlinearEW.OrderedSecond

/-! # Square summability of the ordered one-endpoint kernels -/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

theorem energy_zero (e : Ends) (α κ M : ℝ) {t : ℝ} (ht : 0 < t) :
    energy e 0 α κ M t = 1 := by
  simp only [energy,times_zero,rowLaw,lintegral_dirac,chi_zero,ENNReal.ofReal_one,mul_one]
  cases e with
  | free | point => simp [shape,physical,reciprocal]
  | bridge =>
    simp [shape,physical,reciprocal,lengths]
    rw [← ENNReal.ofReal_mul ht.le,mul_inv_cancel₀ ht.ne',ENNReal.ofReal_one]

theorem tsum_head (f : ℕ → ℝ≥0∞) :
    (∑' n, f n) = f 0 + ∑' n, f (n+1) := by
  rw [ENNReal.tsum_eq_iSup_nat' (Filter.tendsto_add_atTop_nat 1),
    ENNReal.tsum_eq_iSup_nat,ENNReal.add_iSup]
  exact iSup_congr fun n => (sum_range_succ' f n).trans (add_comm _ _)

theorem energy_tail {e : Ends} {α κ M t B : ℝ} (ht : 0 < t)
    (h : (∑' n, energy e n α κ M t) ≤ ENNReal.ofReal B) :
    (∑' n, energy e (n+1) α κ M t) ≤ ENNReal.ofReal (B-1) := by
  rw [tsum_head,energy_zero _ _ _ _ ht] at h
  have hB := (ENNReal.one_le_ofReal).mp ((le_add_of_nonneg_right bot_le).trans h)
  apply ENNReal.le_of_add_le_add_left (a := 1) ENNReal.one_ne_top
  conv_rhs =>
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hB),
      add_sub_cancel]
  exact h

variable {α β b L t T κ : ℝ} {g : ℝ × Plane → ℝ≥0∞} {G : ℝ≥0∞}

theorem point_kernel_energy (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G)
    (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b) (ht : 0 < t)
    (hk : α * β ^ α = κ * (2-α)^2) (L : ℝ) (x : Plane) (n : ℕ) :
    (∫⁻ p, ‖Ordered.maskedKernel (weight β b L) 0 g
      (atomChi .point (2-α) (β*L) t β) (t,x) n p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) n t) ≤
      G^2 * energy .point n α κ (β*L) t := by
  refine mask_energy ha hβ hb hk L n .point
    (K := Ordered.heatKernel (weight β b L) 0 g n (t,x)) (R := traceRow heat g n (t,x))
    ?_ ?_ ?_
  · exact measurable_traceRow measurable_heat hg _ measurable_const measurable_fst measurable_snd
  · intro p
    exact (Ordered.heatKernel_le _ _ _ _ _ _).trans_eq (heatProduct_rows β b L g n (t,x) p)
  · intro u hu
    exact point_square hG ht hu

theorem point_kernel_sum (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G)
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) (x : Plane) :
    (∑' n, ∫⁻ p, ‖Ordered.maskedKernel (weight β b L) 0 g
      (atomChi .point (2-α) (β*L) t β) (t,x) (n+1) p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      G^2 * ENNReal.ofReal (enlargedU (zParam κ (β*L) (2-α)) (T*(2-α)) - 1) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (energy_tail ht
    (point_series_bound ha' hκ hM hT (ht.le.trans hT) hz hr)))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => point_kernel_energy hg hG ha hβ hb ht hk L x (n+1)

theorem point_second (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G) (hG' : G ≠ ∞)
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) (x : Plane) :
    Ordered.SecondSeries (intensity 2 α) t
      (Ordered.maskedKernel (weight β b L) 0 g (atomChi .point (2-α) (β*L) t β) (t,x)) where
  meas n := ((atomChi_mask _ _ _ _ _).meas n).mul
    (Ordered.measurable_heatKernel_at (measurable_weight _ _ _) hg 0 n _)
  finite := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hG') ENNReal.ofReal_ne_top)
    (point_kernel_sum hg hG ha ha' hβ hb hM ht hT hk hκ hz hr x)

end NonlinearEW.Positive
