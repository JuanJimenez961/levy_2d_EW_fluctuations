import NonlinearEW.PositiveSpatialMass

/-!
# Square summability for tested spatial kernels

Either boundary may provide the integrable function. The spatial
factor records explicitly which boundary supplies that estimate.
-/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat

/-- Supremum bounds on the two ends and an integral bound on at least one. -/
structure SpatialEnds (g : ℝ × Plane → ℝ≥0∞) (h : Plane → ℝ) (B : ℝ≥0∞) : Prop where
  profile : Measurable g
  test : Measurable h
  bounds : ∃ G H : ℝ≥0∞, (∀ q, 0 < q.1 → g q ≤ G) ∧ (∀ x, ‖h x‖ₑ ≤ H) ∧
    (H * (∫⁻ x, ‖h x‖ₑ) * G^2 ≤ B ∨
      ∃ A, (∀ s, 0 < s → (∫⁻ y, g (s,y)) ≤ A) ∧ H^2 * (G*A) ≤ B)

variable {α β b L t T κ : ℝ} {g : ℝ × Plane → ℝ≥0∞} {h : Plane → ℝ} {B : ℝ≥0∞}

theorem SpatialEnds.of_test (hg : Measurable g) (hh : Measurable h) {G H : ℝ≥0∞}
    (hG : ∀ q, 0 < q.1 → g q ≤ G) (hH : ∀ x, ‖h x‖ₑ ≤ H) :
    SpatialEnds g h (H * (∫⁻ x, ‖h x‖ₑ) * G^2) :=
  ⟨hg,hh,G,H,hG,hH,.inl le_rfl⟩

theorem SpatialEnds.of_initial (hg : Measurable g) (hh : Measurable h) {G H A : ℝ≥0∞}
    (hG : ∀ q, 0 < q.1 → g q ≤ G) (hH : ∀ x, ‖h x‖ₑ ≤ H)
    (hA : ∀ s, 0 < s → (∫⁻ y, g (s,y)) ≤ A) :
    SpatialEnds g h (H^2 * (G*A)) :=
  ⟨hg,hh,G,H,hG,hH,.inr ⟨A,hA,le_rfl⟩⟩

theorem SpatialEnds.square (hB : SpatialEnds g h B) {n : ℕ} {u : Row}
    (hu : descending (n+1) t u) :
    (∫⁻ w, spatialRow g n t h u w ^ 2 ∂rowLaw volume (n+1)) ≤
      B * shape .free (n+1) t u := by
  obtain ⟨G,H,hG,hH,hh|⟨A,hA,hh⟩⟩ := hB.bounds
  · exact (spatial_square_test hB.profile hB.test hG hH hu).trans (mul_le_mul' hh le_rfl)
  · exact (spatial_square_initial hB.profile hB.test hG hH hA hu).trans (mul_le_mul' hh le_rfl)

theorem free_kernel_energy (hB : SpatialEnds g h B)
    (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b)
    (hk : α * β ^ α = κ * (2-α)^2) (L t : ℝ) (n : ℕ) :
    (∫⁻ p, ‖Ordered.maskedSpatialKernel (weight β b L) 0 g
      (atomChi .free (2-α) (β*L) t β) t h (n+1) p‖ₑ ^ 2 ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      B * energy .free (n+1) α κ (β*L) t :=
  mask_energy ha hβ hb hk L (n+1) .free
    (K := Ordered.spatialKernel (weight β b L) 0 g (n+1) t h)
    (spatialRow_measurable hB.profile n t hB.test)
    (spatialRow_bound hB.test _ _ _ _ _ _) (fun _ => hB.square)

theorem free_kernel_sum (hB : SpatialEnds g h B)
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) :
    (∑' n, ∫⁻ p, ‖Ordered.maskedSpatialKernel (weight β b L) 0 g
      (atomChi .free (2-α) (β*L) t β) t h (n+1) p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      B * ENNReal.ofReal (T * (4*Real.pi*(2-α)) *
        enlargedC (zParam κ (β*L) (2-α)) (T*(2-α))) := by
  refine le_trans ?_ (mul_le_mul' le_rfl (free_series_bound ha' hκ hM hT (ht.le.trans hT) hz hr))
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => free_kernel_energy hB ha hβ hb hk L t n

theorem free_second (hB : SpatialEnds g h B) (hB' : B ≠ ∞)
    (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hM : 0 < β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2) (hκ : 0 ≤ κ)
    (hz : zParam κ (β*L) (2-α) ∈ Ioo 0 radius)
    (hr : T*(2-α)*C (zParam κ (β*L) (2-α)) < 1) :
    Ordered.SecondSeries (intensity 2 α) t
      (Ordered.maskedSpatialKernel (weight β b L) 0 g (atomChi .free (2-α) (β*L) t β) t h) where
  meas := Ordered.measurable_maskedSpatialKernel (measurable_weight _ _ _) hB.profile 0
    (atomChi_mask _ _ _ _ _) t hB.test
  finite := ne_top_of_le_ne_top (ENNReal.mul_ne_top hB' ENNReal.ofReal_ne_top)
    (free_kernel_sum hB ha ha' hβ hb hM ht hT hk hκ hz hr)

end NonlinearEW.Positive
