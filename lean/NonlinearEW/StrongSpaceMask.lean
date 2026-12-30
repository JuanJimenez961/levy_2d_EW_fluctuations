import NonlinearEW.StrongSpaceClock
import NonlinearEW.PositiveSpatialTrace
import NonlinearEW.Heat

/-!
# Testing the last heat kernel before taking absolute values
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.StrongSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β b L κ G ρ t T M r e : ℝ}

open NonlinearEW.Positive
attribute [local irreducible] StablePAM.heat evolve

theorem weighted_mask (ha : 0 ≤ α) (ha' : α < 2) (hβ : 0 < β) (hb : 0 ≤ b)
    (hk : α * β ^ α = κ * (2-α)^2) (L : ℝ) (n : ℕ)
    {K : Ordered.Path Plane → ℝ} {R : Row → (ℕ → Plane) → ℝ≥0∞}
    {J : ℝ → ℝ≥0∞}
    (hR : Measurable (uncurry R))
    (hK : ∀ p, ‖K p‖ₑ ≤ band β b L (n+1) t p * R (clockRow p) (placeRow p))
    (hB : ∀ u, descending (n+1) t u →
      (∫⁻ w, R u w ^ 2 ∂rowLaw volume (n+1)) ≤ J (u 0) * shape .free (n+1) t u) :
    (∫⁻ p, ‖atomChi .point (2-α) (β*L) t β (n+1) p * K p‖ₑ ^ 2
      ∂Ordered.simplex (intensity 2 α) (n+1) t) ≤
      withWeight n α κ (β*L) t J := by
  let F (u v : Row) (w : ℕ → Plane) := physical (n+1) v *
    ENNReal.ofReal (chi .free (n+1) (2-α) (β*L) t u v) * R u w ^ 2
  have hF : Measurable fun a : Row × Row × (ℕ → Plane) => F a.1 a.2.1 a.2.2 := by
    unfold F
    exact Measurable.mul (by fun_prop)
      ((hR.comp (measurable_fst.prodMk measurable_snd.snd)).pow_const 2)
  calc
    _ ≤ ∫⁻ p, band β 0 L (n+1) t p * F (clockRow p) (sizeRow β p) (placeRow p)
        ∂Ordered.simplex (intensity 2 α) (n+1) t := by
      refine lintegral_mono fun p => (mask_pointwise hb _ _ _ _ _ _ _ p (hK p)).trans ?_
      exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (unpin (sub_nonneg.mpr ha'.le) _ _ _ _ _))) le_rfl)
    _ ≤ _ := by
      rw [intensity,ordered_rows ha hβ L (n+1) t volume (F := F) hF,hk,withWeight]
      refine lintegral_mono_ae ?_
      filter_upwards [times_ae (n+1) t] with u hu
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun v => ?_
      unfold F
      rw [lintegral_const_mul _ (by exact (measurable_section hR u).pow_const 2)]
      exact (mul_le_mul' le_rfl (hB u hu)).trans (le_of_eq (by ring))

variable {h : Plane → ℝ}

def response (h : Plane → ℝ) (t s : ℝ) := ∫⁻ y, ‖evolve h (t-s) y‖ₑ ^ 2

lemma response_meas (hh : Measurable h) (t : ℝ) : Measurable (response h t) := by
  have h₁ := (measurable_evolve hh).comp (show Measurable (fun p : ℝ × Plane => (t-p.1,p.2)) by fun_prop)
  simp only [Function.comp_def] at h₁
  exact (h₁.eNorm.pow_const (2:ℕ)).lintegral_prod_right'

def shaped (h : Plane → ℝ) (t : ℝ) (n : ℕ) (u : Row) (w : ℕ → Plane) :=
  ‖evolve h (t-u 0) (w 0)‖ₑ *
    traceRow heat (fun _ => 1) n (u 0,w 0) (rest u) (rest w)

lemma shaped_meas (hh : Measurable h) (t : ℝ) (n : ℕ) :
    Measurable (uncurry (shaped h t n)) := by
  unfold uncurry shaped
  exact ((measurable_evolve hh).comp (show Measurable (fun u : Row × (ℕ → Plane) =>
    (t-u.1 0,u.2 0)) by fun_prop)).eNorm.mul
      (measurable_traceRow measurable_heat measurable_const n (by fun_prop) (by fun_prop) (by fun_prop))

lemma shaped_bound (β b L t : ℝ) (h : Plane → ℝ) (n : ℕ) (p : Ordered.Path Plane) :
    ‖Ordered.spatialKernel (weight β b L) 0 (fun _ => 1) (n+1) t h p‖ₑ ≤
      band β b L (n+1) t p * shaped h t n (clockRow p) (placeRow p) := by
  let q := ((clockRow p) 0, (placeRow p) 0)
  let V := band β b L (n+1) t p * traceRow heat (fun _ => 1) n q
    (rest (clockRow p)) (rest (placeRow p))
  have he (x : Plane) : h x *
      Ordered.heatKernel (weight β b L) 0 (fun _ => 1) (n+1) (t,x) p =
      V.toReal * (density (t-q.1) q.2 x * h x) := by
    unfold Ordered.heatKernel
    rw [heatProduct_rows,traceRow,←mul_assoc,ENNReal.toReal_mul,density_symm]
    change h x * (V.toReal * density (t-q.1) x q.2) = _
    ring
  rw [Ordered.spatialKernel]
  simp_rw [he]
  rw [integral_const_mul,eNorm_mul,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  refine (mul_le_mul' ENNReal.ofReal_toReal_le le_rfl).trans_eq ?_
  unfold shaped V q
  rw [evolve]
  dsimp only
  ring

lemma shaped_square (hh : Measurable h) {n : ℕ} {u : Row}
    (hu : descending (n+1) t u) :
    (∫⁻ w, shaped h t n u w ^ 2 ∂rowLaw volume (n+1)) ≤
      response h t (u 0) * shape .free (n+1) t u := by
  have hm := measurable_section (shaped_meas hh t n) u
  have he := (measurable_evolve hh).comp (show Measurable (fun y : Plane => (t-u 0,y)) by fun_prop)
  simp only [Function.comp_def] at he
  rw [row_step _ (by fun_prop),response,←lintegral_mul_const _ (he.eNorm.pow_const _),shape_free_step]
  refine lintegral_mono fun y => ?_
  simp only [shaped,push_zero,rest_push,mul_pow]
  rw [lintegral_const_mul _ (by exact (traceRow_measurable measurable_const _ _ _).pow_const 2)]
  refine mul_le_mul' le_rfl ?_
  have hs := point_square (g:=fun _ => 1) (G:=1) (fun _ _ => le_rfl) (q:=(u 0,y)) hu.1.1 hu.2
  simpa only [one_pow,one_mul] using hs


end NonlinearEW.StrongSpace
