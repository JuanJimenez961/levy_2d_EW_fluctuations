import NonlinearEW.PositiveLongSeries
import NonlinearEW.PositivePointEnergy

/-! # The early-visit bound for the physical point kernels -/
open MeasureTheory StablePAM Set Function Finset Real
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

def early {X : Type} (t r : ℝ) (n : ℕ) (p : Ordered.Path X) :=
  ∃ i < n, (p i).1 ≤ t-r

theorem measurable_early {X : Type} [MeasurableSpace X] (t r : ℝ) (n : ℕ) :
    MeasurableSet {p : Ordered.Path X | early t r n p} :=
  (measurable_oldVisit n t r).preimage measurable_clockRow

theorem ordered_rows_set {X : Type} [Zero X] [MeasurableSpace X]
    {α β : ℝ} (ha : 0 ≤ α) (hβ : 0 < β) (L : ℝ) (n : ℕ) (t : ℝ) (μ : Measure X)
    [SFinite μ] {s : Set Row} (hs : MeasurableSet s)
    {F : Row → Row → (ℕ → X) → ℝ≥0∞}
    (hF : Measurable fun a : Row × Row × (ℕ → X) => F a.1 a.2.1 a.2.2) :
    (∫⁻ p in {p | clockRow p ∈ s}, band β 0 L n t p * F (clockRow p) (sizeRow β p) (placeRow p)
      ∂Ordered.simplex (volume.prod (μ.prod (levyMeasure α))) n t) =
      ∫⁻ u in s, ∫⁻ v, ∫⁻ x, F u v x ∂rowLaw μ n
        ∂rowLaw (sizes α (α * β ^ α) (β*L)) n ∂times n t := by
  let H (u v : Row) (w : ℕ → X) := s.indicator (fun u => F u v w) u
  have hm : Measurable fun a : Row × Row × (ℕ → X) => H a.1 a.2.1 a.2.2 :=
    hF.indicator (hs.preimage measurable_fst)
  have he := ordered_rows ha hβ L n t μ (F := H) hm
  rw [← lintegral_indicator (show MeasurableSet {p : Ordered.Path X | clockRow p ∈ s}
      from hs.preimage measurable_clockRow),← lintegral_indicator hs]
  refine Eq.trans ?_ (he.trans ?_)
  · refine lintegral_congr fun p => ?_
    by_cases hp : clockRow p ∈ s <;> simp [Set.indicator,H,hp]
  · refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ s <;> simp [Set.indicator,H,hu]

variable {α β b L t r T κ : ℝ} {g : ℝ × Plane → ℝ≥0∞} {G : ℝ≥0∞}

theorem early_kernel_energy (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G)
    (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b) (ht : 0 < t)
    (hk : α * β ^ α = κ * (2-α)^2) (L r : ℝ) (x : Plane) (n : ℕ) :
    (∫⁻ p in {p | early t r n p}, ‖Ordered.maskedKernel (weight β b L) 0 g
      (atomChi .point (2-α) (β*L) t β) (t,x) n p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) n t) ≤
      G^2 * longEnergy n α κ (β*L) t r := by
  let F (u v : Row) (w : ℕ → Plane) := physical n v *
    ENNReal.ofReal (chi .point n (2-α) (β*L) t u v) * traceRow heat g n (t,x) u w ^ 2
  have hF : Measurable fun a : Row × Row × (ℕ → Plane) => F a.1 a.2.1 a.2.2 := by
    unfold F
    exact Measurable.mul (by fun_prop)
      ((measurable_traceRow measurable_heat hg n measurable_const measurable_fst
        measurable_snd.snd).pow_const 2)
  calc
    _ ≤ ∫⁻ p in {p | clockRow p ∈ {u | oldVisit n t r u}},
        band β 0 L n t p * F (clockRow p) (sizeRow β p) (placeRow p)
        ∂Ordered.simplex (intensity 2 α) n t := by
      refine lintegral_mono fun p => mask_pointwise hb .point (2-α) (β*L) t β L n p
        (k := Ordered.heatKernel (weight β b L) 0 g n (t,x) p)
        (r := traceRow heat g n (t,x) (clockRow p) (placeRow p)) ?_
      exact (Ordered.heatKernel_le _ _ _ _ _ _).trans_eq (heatProduct_rows β b L g n (t,x) p)
    _ ≤ _ := by
      rw [intensity,ordered_rows_set ha hβ L n t volume (measurable_oldVisit _ _ _) (F := F) hF,
        hk,longEnergy,← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (times_ae n t)] with u hu
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun v => ?_
      unfold F
      rw [lintegral_const_mul _ (by exact (traceRow_measurable hg n (t,x) u).pow_const 2)]
      exact (mul_le_mul' le_rfl (point_square (q := (t,x)) hG ht hu)).trans (le_of_eq (by ring))

theorem early_kernel_sum (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G)
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (hr : 0 < r) (hrt : r ≤ t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hd : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) (x : Plane) :
    (∑' n, ∫⁻ p in {p | early t r (n+1) p}, ‖Ordered.maskedKernel (weight β b L) 0 g
      (atomChi .point (2-α) (β*L) t β) (t,x) (n+1) p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      G^2 * ENNReal.ofReal ((2-α) * (1+log (T/r)) *
        enlargedU (zParam κ (β*L) (2-α)) (T*(2-α)) *
        enlargedC (zParam κ (β*L) (2-α)) (T*(2-α))) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (long_series_bound ha' hκ hM hr hrt hT hz hd))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => early_kernel_energy hg hG ha hβ hb (hr.trans_le hrt) hk L r x (n+1)

def earlyConstant (g b T : ℝ) :=
  (1 + |log T|) * (2 * U (buffer g b)) * (2 * baseConstant g b)

theorem Region.early_bound {M τ g b : ℝ} (h : Region κ M τ T g b) (hr : 0 < r) (hT : r ≤ T) :
    τ * (1+log (T/r)) * enlargedU (zParam κ M τ) (T*τ) * enlargedC (zParam κ M τ) (T*τ) ≤
      earlyConstant g b T * κ * τ * (1 + |log r|) := by
  have h₁ : 0 ≤ 1 + log (T/r) := add_nonneg zero_le_one (log_nonneg ((one_le_div hr).mpr hT))
  have h₂ : 1 + log (T/r) ≤ (1+|log T|)*(1+|log r|) := by
    rw [log_div h.horizon.ne' hr.ne']
    nlinarith [le_abs_self (log T),neg_le_abs (log r),mul_nonneg (abs_nonneg (log T))
      (abs_nonneg (log r))]
  have hu := U_pos (buffer g b)
  have hp := h.pos
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hp.le)
    h.enlargedU_le (enlargedU_nonneg h.denominator) (by positivity))
    h.enlargedC_linear (enlargedC_nonneg h.inside h.denominator) (by positivity)).trans
      (le_of_eq ?_)
  unfold earlyConstant
  ring

theorem early_uniform {g₀ b₀ : ℝ} (hg : Measurable g) (hG : ∀ q, 0 < q.1 → g q ≤ G)
    (hβ : 0 < β) (hb : 0 ≤ b) (hr : 0 < r) (hrt : r ≤ t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (h : Region κ (β*L) (2-α) T g₀ b₀) (x : Plane) :
    (∑' n, ∫⁻ p in {p | early t r (n+1) p}, ‖Ordered.maskedKernel (weight β b L) 0 g
      (atomChi .point (2-α) (β*L) t β) (t,x) (n+1) p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      G^2 * ENNReal.ofReal (earlyConstant g₀ b₀ T * κ * (2-α) * (1 + |log r|)) := by
  exact (early_kernel_sum hg hG (by linarith [h.small]) (sub_pos.mp h.pos) hβ hb h.cap_pos
    hr hrt hT hk h.lambda.le h.inside h.denominator x).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (h.early_bound hr (hrt.trans hT))))

end NonlinearEW.Positive
