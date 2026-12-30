import NonlinearEW.PositiveChainSeries
import NonlinearEW.PositiveTrace
import NonlinearEW.OrderedMasked
import NonlinearEW.OrderedSpatialKernel

/-!
# Bounding an ordered second moment by the time and size energy

The location-dependent majorant is squared before spatial integration.
The two size factors yield the physical squared-size law, and the
averaged mask is used only once since it lies in the unit interval.
-/
open MeasureTheory StablePAM Set Function Finset
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

abbrev Plane := Fin 2 → ℝ

theorem weight_square_le {b : ℝ} (hb : 0 ≤ b) (β L z : ℝ) :
    weight β b L z ^ 2 ≤ weight β 0 L z * ENNReal.ofReal (β * z) := by
  rw [sq]
  apply mul_le_mul' (weight_mono_lower hb _ _ _)
  unfold weight
  by_cases h : z ∈ Set.Ioc b L <;> simp [h]

theorem band_square_le {X : Type} {b : ℝ} (hb : 0 ≤ b) (β L : ℝ)
    (n : ℕ) (t : ℝ) (p : Ordered.Path X) :
    band β b L n t p ^ 2 ≤ band β 0 L n t p * physical n (sizeRow β p) := by
  by_cases h : descending n t (clockRow p)
  · rw [band,band,Set.indicator_of_mem h,Set.indicator_of_mem h,visitWeight,visitWeight,
      physical,← Finset.prod_pow,← prod_mul_distrib]
    exact prod_le_prod fun _ _ => weight_square_le hb _ _ _
  · simp [band,Set.indicator,h]

theorem atomChi_square_le {X : Type} (e : Ends) (τ M t β : ℝ) (n : ℕ) (p : Ordered.Path X) :
    ‖atomChi e τ M t β n p‖ₑ ^ 2 ≤ ENNReal.ofReal (chi e n τ M t (clockRow p) (sizeRow β p)) := by
  rw [atomChi,Real.eNorm_eq_ofReal (chi_nonneg _ _ _ _ _ _ _),sq]
  exact mul_le_of_le_one_right bot_le (ENNReal.ofReal_le_one.mpr (chi_le_one _ _ _ _ _ _ _))

theorem mask_pointwise {b : ℝ} (hb : 0 ≤ b) (e : Ends) (τ M t β L : ℝ) (n : ℕ)
    (p : Ordered.Path Plane) {k : ℝ} {r : ℝ≥0∞} (hr : ‖k‖ₑ ≤ band β b L n t p * r) :
    ‖atomChi e τ M t β n p * k‖ₑ ^ 2 ≤
      band β 0 L n t p * (physical n (sizeRow β p) *
        ENNReal.ofReal (chi e n τ M t (clockRow p) (sizeRow β p)) * r ^ 2) := by
  rw [eNorm_mul,mul_pow]
  refine (mul_le_mul' (atomChi_square_le _ _ _ _ _ _ _) (pow_le_pow_left' hr 2)).trans ?_
  rw [mul_pow]
  exact (mul_le_mul' le_rfl (mul_le_mul' (band_square_le hb _ _ _ _ _) le_rfl)).trans
    (le_of_eq (by ring))

theorem mask_energy {α β κ b t : ℝ} (ha : 0 ≤ α) (hβ : 0 < β) (hb : 0 ≤ b)
    (hk : α * β ^ α = κ * (2-α)^2) (L : ℝ) (n : ℕ) (e : Ends)
    {K : Ordered.Path Plane → ℝ} {R : Row → (ℕ → Plane) → ℝ≥0∞} {B : ℝ≥0∞}
    (hR : Measurable (uncurry R))
    (hK : ∀ p, ‖K p‖ₑ ≤ band β b L n t p * R (clockRow p) (placeRow p))
    (hB : ∀ u, descending n t u →
      (∫⁻ w, R u w ^ 2 ∂rowLaw volume n) ≤ B * shape e n t u) :
    (∫⁻ p, ‖atomChi e (2-α) (β*L) t β n p * K p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) n t) ≤
      B * energy e n α κ (β*L) t := by
  let F (u v : Row) (w : ℕ → Plane) := physical n v *
    ENNReal.ofReal (chi e n (2-α) (β*L) t u v) * R u w ^ 2
  have hF : Measurable fun a : Row × Row × (ℕ → Plane) => F a.1 a.2.1 a.2.2 := by
    unfold F
    exact Measurable.mul (by fun_prop)
      ((hR.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2)
  calc
    _ ≤ ∫⁻ p, band β 0 L n t p * F (clockRow p) (sizeRow β p) (placeRow p)
        ∂Ordered.simplex (intensity 2 α) n t :=
      lintegral_mono fun p => mask_pointwise hb _ _ _ _ _ _ _ p (hK p)
    _ ≤ _ := by
      rw [intensity,ordered_rows ha hβ L n t volume (F := F) hF,hk,energy,
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono_ae ?_
      filter_upwards [times_ae n t] with u hu
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun v => ?_
      unfold F
      rw [lintegral_const_mul _ (by exact (measurable_section hR u).pow_const 2)]
      exact (mul_le_mul' le_rfl (hB u hu)).trans (le_of_eq (by ring))

end NonlinearEW.Positive
