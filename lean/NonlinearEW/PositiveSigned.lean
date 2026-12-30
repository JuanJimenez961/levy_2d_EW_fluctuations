import NonlinearEW.PositiveTrace
import NonlinearEW.PositiveBadBound

/-!
# Ordered signed error against the heat products

The estimates include the exact leading harmonic end factor. A
positive lower cutoff can only reduce the nonnegative integral.
-/
open MeasureTheory StablePAM Real Finset Function
open scoped ENNReal
noncomputable section
namespace NonlinearEW.Positive

theorem mobius_ratio {X : Type} [Zero X] {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t)
    {n : ℕ} {p : Ordered.Path X} (hp : Ordered.between 0 n t p)
    (M β q : ℝ) (J : Finset ℕ) (e : Ends) :
    ‖Ordered.mobius (atomChi e τ M t β) n p‖ₑ *
        ENNReal.ofReal (ratio e n t J (clockRow p) (sizeRow β p) ^ q) ≤
      2^n * ∫⁻ E, badWeight e n τ M t q J (clockRow p) (sizeRow β p) E
        ∂rowLaw marks (n+1) := by
  rw [← mobius_eq hτ ht hp]
  refine (mul_le_mul' (eNorm_integral_le_lintegral_eNorm _) le_rfl).trans ?_
  rw [← lintegral_mul_const _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun E => ?_
  unfold badWeight
  split
  · apply mul_le_mul' _ le_rfl
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal (defect_bound _ _)).trans (le_of_eq
      (by simp [ENNReal.ofReal_pow]))
  next h =>
    rw [not_ne_iff.mp h,eNorm_zero,zero_mul,mul_zero]

variable {d : ℕ} {g : ℝ × (Fin d → ℝ) → ℝ≥0∞}

theorem heat_mobius_raw (hg : IsHarmonic heat volume 0 g)
    {α β b t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 2) (hβ : 0 < β) (hb : 0 ≤ b) (ht : 0 < t)
    (L q : ℝ) (n : ℕ) (J : Finset ℕ) (x : Fin d → ℝ) (e : Ends) :
    (∫⁻ p, Ordered.heatProduct (weight β b L) 0 g n (t,x) p *
        (‖Ordered.mobius (atomChi e (2-α) (β*L) t β) n p‖ₑ *
          ENNReal.ofReal (ratio e n t J (clockRow p) (sizeRow β p) ^ q))
      ∂Ordered.simplex (intensity d α) n t) ≤
      g (t,x) * (2^n * badIntegral e n α (α*β^α) (β*L) t q J) := by
  let F (u v : Row) : ℝ≥0∞ :=
    2^n * ∫⁻ E, badWeight e n (2-α) (β*L) t q J u v E ∂rowLaw marks (n+1)
  have hF : Measurable (uncurry F) := by unfold F uncurry; fun_prop
  calc
    _ ≤ ∫⁻ p, Ordered.heatProduct (weight β b L) 0 g n (t,x) p * F (clockRow p) (sizeRow β p)
          ∂Ordered.simplex (intensity d α) n t := by
      refine lintegral_mono fun p => ?_
      by_cases hp : Ordered.between 0 n t p
      · exact mul_le_mul' le_rfl (mobius_ratio (sub_nonneg.mpr ha') ht hp _ _ _ _ _)
      · have h : ¬descending n t (clockRow p) := mt Ordered.between_zero_iff.mpr hp
        rw [heatProduct_rows,band,Set.indicator_of_notMem h,zero_mul,zero_mul,zero_mul]
    _ ≤ _ := by
      refine (heatProduct_integral_le hg ha hβ hb L n (t,x) hF).trans (le_of_eq ?_)
      unfold F badIntegral
      simp_rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤))]

/-- Ordered signed estimate including any selected-gap ratio. -/
theorem heat_mobius_ratio (hg : IsHarmonic heat volume 0 g)
    {α β b L t T κ q : ℝ} (ha : 1+q < α) (ha' : α < 2) (hq : 0 ≤ q)
    (hβ : 0 < β) (hb : 0 ≤ b) (hM : 1 ≤ β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2)
    {n : ℕ} (hn : 0 < n) {J : Finset ℕ} (hJ : J ⊆ range n)
    (x : Fin d → ℝ) (e : Ends) :
    (∫⁻ p, Ordered.heatProduct (weight β b L) 0 g n (t,x) p *
        (‖Ordered.mobius (atomChi e (2-α) (β*L) t β) n p‖ₑ *
          ENNReal.ofReal (ratio e n t J (clockRow p) (sizeRow β p) ^ q))
      ∂Ordered.simplex (intensity d α) n t) ≤
      g (t,x) * (2^n * ENNReal.ofReal (badBound e n α κ (β*L) T q)) := by
  have ha₀ : 0 < α := by linarith
  have hκ : 0 ≤ κ := by
    have hp : 0 < κ * (2-α)^2 := hk ▸ (by positivity : 0 < α * β^α)
    exact (pos_of_mul_pos_left hp (sq_nonneg _)).le
  refine (heat_mobius_raw hg ha₀.le ha'.le hβ hb ht L q n J x e).trans ?_
  rw [hk]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (bad_bound ha ha' hq hκ hM ht hT hn hJ e))

/-- Ordered signed estimate for bounded test functionals. -/
theorem heat_mobius (hg : IsHarmonic heat volume 0 g)
    {α β b L t T κ : ℝ} (ha : 1 < α) (ha' : α < 2)
    (hβ : 0 < β) (hb : 0 ≤ b) (hM : 1 ≤ β*L) (ht : 0 < t) (hT : t ≤ T)
    (hk : α * β ^ α = κ * (2-α)^2)
    {n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) (e : Ends) :
    (∫⁻ p, Ordered.heatProduct (weight β b L) 0 g n (t,x) p *
        ‖Ordered.mobius (atomChi e (2-α) (β*L) t β) n p‖ₑ
      ∂Ordered.simplex (intensity d α) n t) ≤
      g (t,x) * (2^n * ENNReal.ofReal (badBound e n α κ (β*L) T 0)) := by
  simpa only [Real.rpow_zero,ENNReal.ofReal_one,mul_one] using
    (heat_mobius_ratio hg (by simpa) ha' (le_refl (0:ℝ)) hβ hb hM ht hT hk hn
      (empty_subset _) x e)

end NonlinearEW.Positive
