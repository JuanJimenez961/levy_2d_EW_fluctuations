import NonlinearEW.PositiveStrictClock
import NonlinearEW.PositiveStrictTree

/-!
# Disintegration of the spatial energy

The mass of the inner heat chain, with its latest location integrated
against a signed end factor squared, separates into a time-slice
energy and an explicit reciprocal-gap density.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
open Real Finset
attribute [local irreducible] StablePAM.heat
variable {τ α β L κ t M b l r : ℝ} {n : ℕ} {δ u v : Row}
    {B : ℝ × Plane → ℝ} {p : Ordered.Path Plane}

def sliceSquare (B : ℝ × Plane → ℝ) (s : ℝ) := ∫⁻ y, ‖B (s,y)‖ₑ ^ 2

@[fun_prop] theorem sliceSquare_meas (hB : Measurable B) : Measurable (sliceSquare B) :=
  (hB.eNorm.pow_const (2:ℕ)).lintegral_prod_right'

theorem innerHeat_sq_mass (hu : descending (n+1) t u) (x : Plane) :
    (∫⁻ w, innerHeat n u (push x w) ^ 2 ∂rowLaw volume n) = shape .free (n+1) t u := by
  rw [shape_free_step]
  simp only [innerHeat,push_zero,rest_push]
  have hu' : descending n (u 0,x).1 (rest u) := hu.2
  simp_rw [traceRow_square (fun _ => 1) hu',one_pow]
  rw [lintegral_const_mul _ (by
    exact measurable_traceRow halfHeat_transition.measurable measurable_const _
      measurable_const measurable_const measurable_id),
    traceRow_mass halfHeat_transition halfHeat_flat hu',mul_one]

theorem innerHeat_mass (hB : Measurable B) (hu : descending (n+1) t u) :
    (∫⁻ w, ‖B (u 0,w 0)‖ₑ ^ 2 * innerHeat n u w ^ 2 ∂rowLaw volume (n+1)) =
      sliceSquare B (u 0) * shape .free (n+1) t u := by
  have hm : Measurable fun x => ‖B (u 0,x)‖ₑ ^ 2 :=
    (hB.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const _
  rw [row_step n (by fun_prop),sliceSquare,← lintegral_mul_const _ hm]
  exact lintegral_congr fun x => by
    simp only [push_zero]
    rw [lintegral_const_mul _ (by fun_prop),innerHeat_sq_mass hu]

theorem innerHeat_finite (n : ℕ) (u : Row) (w : ℕ → Plane) : innerHeat n u w ≠ ∞ := by
  induction n generalizing u w with
  | zero => simp [innerHeat,traceRow]
  | succ n ih =>
    exact ENNReal.mul_ne_top (ih (rest u) (rest w))
      (heat_ne_top (u 0-rest u 0) (w 0) (rest w 0))

theorem innerProduct_finite (β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    innerProduct β L n p ≠ ∞ := by
  refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => ?_) (innerHeat_finite _ _ _)
  by_cases h : (p i).2.2 ∈ Set.Ioc 0 L
  · rw [weight,indicator_of_mem h]
    exact ENNReal.ofReal_ne_top
  · simp [weight,h]

theorem visitWeight_square (β L : ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    visitWeight β 0 L n p ^ 2 = visitWeight β 0 L n p * physical n (sizeRow β p) := by
  rw [visitWeight,physical,← Finset.prod_pow,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : (p i).2.2 ∈ Set.Ioc 0 L <;> simp [weight,h,sizeRow,sq]

/-- Nonnegative functions of time and size under the squared-chain measure. -/
def dataMass (n : ℕ) (α κ M t : ℝ) (F : Row → Row → ℝ≥0∞) :=
  ∫⁻ u, ∫⁻ v, shape .free (n+1) t u * physical (n+1) v * F u v
    ∂rowLaw (sizes α (κ*(2-α)^2) M) (n+1) ∂times (n+1) t

def freeSquare (n : ℕ) (β L t : ℝ) (B : ℝ × Plane → ℝ)
    (F : Row → Row → ℝ≥0∞) : Ordered.Path Plane → ℝ≥0∞ :=
  {p | descending (n+1) t (clockRow p)}.indicator
    fun p => F (clockRow p) (sizeRow β p) * ‖B ((p 0).1,(p 0).2.1)‖ₑ ^ 2 * innerProduct β L n p ^ 2

theorem freeSquare_mass (ha : 0 ≤ α) (hβ : 0 < β)
    (he : α * β ^ α = κ * (2-α)^2) (L t : ℝ) (hB : Measurable B) (n : ℕ)
    {F : Row → Row → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    (∫⁻ p, freeSquare n β L t B F p ∂Ordered.simplex (intensity 2 α) (n+1) t) =
      dataMass n α κ (β*L) t (fun u v => F u v * sliceSquare B (u 0)) := by
  let G (u v : Row) (w : ℕ → Plane) := physical (n+1) v * F u v *
    (‖B (u 0,w 0)‖ₑ ^ 2 * innerHeat n u w ^ 2)
  have hm : Measurable fun a : Row × Row × (ℕ → Plane) => G a.1 a.2.1 a.2.2 :=
    (Measurable.mul (by fun_prop) (hF.comp (measurable_fst.prodMk measurable_snd.fst))).mul
      (by fun_prop)
  have hf (p : Ordered.Path Plane) : freeSquare n β L t B F p =
      band β 0 L (n+1) t p * G (clockRow p) (sizeRow β p) (placeRow p) := by
    by_cases h : descending (n+1) t (clockRow p)
    · rw [freeSquare,band,indicator_of_mem h,indicator_of_mem h,
        innerProduct,mul_pow,visitWeight_square]
      have hb : B ((p 0).1,(p 0).2.1) = B (clockRow p 0,placeRow p 0) := rfl
      rw [hb]
      unfold G
      ring
    · simp [band,freeSquare,h]
  simp_rw [hf]
  rw [intensity,ordered_rows ha hβ L _ _ volume (F := G) hm,he,dataMass]
  apply lintegral_congr_ae
  filter_upwards [times_ae (n+1) t] with u hu
  refine lintegral_congr fun v => ?_
  unfold G
  rw [lintegral_const_mul _ (by fun_prop),innerHeat_mass hB hu]
  ring


def retention (n : ℕ) (τ M b l r : ℝ) (u v : Row) :=
  {v | retained n τ M b l r u v}.indicator (fun _ => (1:ℝ≥0∞)) v

@[fun_prop] theorem retention_meas {D : Type} [MeasurableSpace D] (n : ℕ) (τ M b l r : ℝ)
    {u v : D → Row} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a => retention n τ M b l r (u a) (v a) :=
  (measurable_const.indicator (measurableSet_retained n τ M b l r hu hv))

theorem dataMass_retention (n : ℕ) (α κ M b t l r : ℝ) (F : ℝ → ℝ≥0∞) :
    dataMass n α κ M t (fun u v => retention n (2-α) M b l r u v * F (u 0)) =
      cellIntegral n t l r F (strictDensity n α κ M b) := by
  refine lintegral_congr fun u => ?_
  by_cases hc : withinCell (n+1) l r u
  · rw [indicator_of_mem hc,strictDensity,← mul_assoc,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun v => ?_
    have he : retained n (2-α) M b l r u v ↔ StrictAt n (2-α) M b (internal n t u) v :=
      ⟨fun h => h.2.congr (fun _ hi => internal_eq _ _ hi) (fun _ _ => rfl),fun h =>
        ⟨hc,h.congr (fun _ hi => (internal_eq _ _ hi).symm) (fun _ _ => rfl)⟩⟩
    dsimp only
    by_cases h : StrictAt n (2-α) M b (internal n t u) v
    · rw [retention, indicator_of_mem (he.mpr h),strictShape,indicator_of_mem h,
        shape,internal,reciprocal_erase_last,Nat.add_sub_cancel]
      ring
    · rw [retention, indicator_of_notMem (mt he.mp h),strictShape,indicator_of_notMem h]
      simp
  · rw [indicator_of_notMem hc]
    simp [retention,indicator,retained,hc]

theorem strict_square (hl : 0 ≤ l) (hr : r ≤ t)
    (n : ℕ) (τ β L b : ℝ) (B : ℝ × Plane → ℝ) (p : Ordered.Path Plane) :
    ‖strictKernel τ β L b l r B n p‖ₑ ^ 2 =
      freeSquare n β L t B (retention n τ (β*L) b l r) p := by
  by_cases h : retained n τ (β*L) b l r (clockRow p) (sizeRow β p)
  · rw [strictKernel_eq h,freeSquare,indicator_of_mem (h.descending hl hr),
      retention,indicator_of_mem h,one_mul,eNorm_mul,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (innerProduct_finite _ _ _ _),
      mul_pow]
  · simp [strictKernel_zero h,freeSquare,indicator,retention,h]

theorem strict_energy (ha : 0 ≤ α) (hβ : 0 < β)
    (he : α * β ^ α = κ * (2-α)^2) (hl : 0 ≤ l) (hr : r ≤ t)
    (L b : ℝ) (hB : Measurable B) (n : ℕ) :
    (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) =
      cellIntegral n t l r (sliceSquare B) (strictDensity n α κ (β*L) b) := by
  simp_rw [strict_square hl hr]
  rw [freeSquare_mass ha hβ he L t hB n (by unfold uncurry; fun_prop),dataMass_retention]

theorem strict_energy_bounds (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hk : 0 ≤ κ)
    (he : α * β ^ α = κ * (2-α)^2) (hM : 0 < β*L) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hr : r ≤ t) (hB : Measurable B) (n : ℕ) :
    (∫⁻ s in Set.Ioo (l + n * fromLog (2-α) 1 b) r, sliceSquare B s) *
        ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) ≤
      (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ∧
    (∫⁻ p, ‖strictKernel (2-α) β L b l r B n p‖ₑ ^ 2
        ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      (∫⁻ s in Set.Ioo l r, sliceSquare B s) *
        ENNReal.ofReal (strictMass n κ (β*L) (2-α) b) := by
  rw [strict_energy ha hβ he hl hr L b hB,← strictDensity_total n ha' hk hM hb]
  exact cellIntegral_bounds hl hr (sliceSquare_meas hB) (strictDensity_meas _ _ _ _ _)
    (fun _ => strictDensity_support)

end NonlinearEW.Positive
