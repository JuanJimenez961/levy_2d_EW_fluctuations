import NonlinearEW.PositiveBridgeSeries
import NonlinearEW.PositivePointEnergy

/-! # Square summability of the ordered point-source kernels -/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

theorem traceRow_bridge_square (y : Plane) {n : ℕ} {u : Row} {q : ℝ × Plane}
    (ht : 0 < q.1) (hu : descending n q.1 u) (w : ℕ → Plane) :
    traceRow heat (kprof heat 0 y) n q u w ^ 2 =
      heatUnit ^ (n+1) * reciprocal (n+1) (lengths n q.1 u) *
        traceRow halfHeat (kprof halfHeat 0 y) n q u w := by
  induction n generalizing q u w with
  | zero =>
    simp only [traceRow,kprof,sub_zero,Nat.zero_add,pow_one,reciprocal_succ,reciprocal_zero,lengths,
      push_zero,one_mul]
    exact heat_square ht _ _
  | succ n ih =>
    rw [traceRow,traceRow,mul_pow,ih (q := (u 0,w 0)) hu.1.1 hu.2,
      heat_square (sub_pos.mpr hu.1.2),lengths,reciprocal_succ (n+1),rest_push,push_zero,
      pow_succ heatUnit (n+1)]
    ring

theorem bridge_square (y : Plane) {n : ℕ} {u : Row} {q : ℝ × Plane}
    (ht : 0 < q.1) (hu : descending n q.1 u) :
    (∫⁻ w, traceRow heat (kprof heat 0 y) n q u w ^ 2 ∂rowLaw volume n) =
      heat q.1 q.2 y ^ 2 * shape .bridge n q.1 u := by
  have hg := isHarmonic_kprof _ halfHeat_transition 0 y
  have hm : Measurable (traceRow halfHeat (kprof halfHeat 0 y) n q u) :=
    measurable_traceRow halfHeat_transition.measurable hg.measurable _ measurable_const
      measurable_const measurable_id
  have he : ENNReal.ofReal q.1⁻¹ * ENNReal.ofReal q.1 = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ ht.ne',ENNReal.ofReal_one]
  simp_rw [traceRow_bridge_square y ht hu]
  rw [lintegral_const_mul _ hm,traceRow_mass halfHeat_transition hg hu,kprof,sub_zero,
    heat_square ht,shape,pow_succ]
  conv_lhs => rw [← one_mul (heatUnit ^ n),← he]
  ring

variable {α β b L t T κ : ℝ}

theorem bridge_kernel_energy (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b) (ht : 0 < t)
    (hk : α * β ^ α = κ * (2-α)^2) (L : ℝ) (x y : Plane) (n : ℕ) :
    (∫⁻ p, ‖Ordered.maskedKernel (weight β b L) 0 (kprof heat 0 y)
      (atomChi .bridge (2-α) (β*L) t β) (t,x) n p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) n t) ≤
      heat t x y ^ 2 * energy .bridge n α κ (β*L) t := by
  let g := kprof heat 0 y
  have hg : Measurable g := measurable_kprof _ measurable_heat _ _
  refine mask_energy ha hβ hb hk L n .bridge
    (K := Ordered.heatKernel (weight β b L) 0 g n (t,x)) (R := traceRow heat g n (t,x))
    ?_ ?_ ?_
  · exact measurable_traceRow measurable_heat hg _ measurable_const measurable_fst measurable_snd
  · intro p
    exact (Ordered.heatKernel_le _ _ _ _ _ _).trans_eq (heatProduct_rows β b L g n (t,x) p)
  · intro u hu
    exact (bridge_square y (q := (t,x)) ht hu).le

theorem bridge_kernel_sum (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) (x y : Plane) :
    (∑' n, ∫⁻ p, ‖Ordered.maskedKernel (weight β b L) 0 (kprof heat 0 y)
      (atomChi .bridge (2-α) (β*L) t β) (t,x) (n+1) p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      heat t x y ^ 2 * ENNReal.ofReal ((enlargedU (zParam κ (β*L) (2-α)) (T*(2-α))) ^ 2 - 1) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (energy_tail ht
    (bridge_series_bound ha' hκ hM ht hT hz hr)))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => bridge_kernel_energy ha hβ hb ht hk L x y (n+1)

theorem bridge_second (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) (x y : Plane) :
    Ordered.SecondSeries (intensity 2 α) t
      (Ordered.maskedKernel (weight β b L) 0 (kprof heat 0 y)
        (atomChi .bridge (2-α) (β*L) t β) (t,x)) where
  meas n := ((atomChi_mask _ _ _ _ _).meas n).mul
    (Ordered.measurable_heatKernel_at (measurable_weight _ _ _)
      (measurable_kprof _ measurable_heat _ _) 0 n _)
  finite := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (show heat t x y ≠ ∞ by rw [heat_eq]; exact ENNReal.ofReal_ne_top))
    ENNReal.ofReal_ne_top) (bridge_kernel_sum ha ha' hβ hb hM ht hT hk hκ hz hr x y)

end NonlinearEW.Positive
