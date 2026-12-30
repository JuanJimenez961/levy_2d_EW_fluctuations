import NonlinearEW.OrderedWitness
import NonlinearEW.OrderedUniform

/-!
# Pairing on each spatial fiber

The time and mark coordinates are fixed before integrating locations.
For positive block products the admissible test and the band weights are
constant on this fiber. The remaining integral is the Gaussian
comparison for restarted rows.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.Positive (Plane)
attribute [local irreducible] heat
variable {α β κ τ M L a t b K : ℝ}
  {n k l i j : ℕ} {x y : Plane} {p q : Path Plane}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom Plane)} [IsSFiniteKernel N]
open NonlinearEW.Positive (Row clockRow placeRow sizeRow traceRow descending visitWeight
  strictKernel strictKernel_meas strictKernel_eq strict_support retained
  innerHeat innerProduct innerProduct_finite measurable_heat_at sliceSquare Strict StrictAt
  innerGap vertical)
variable {u v : Row} {r s H : ℝ}
open NonlinearEW.Positive (Bits picked incoming cost pinned height marginPath coords
  lengths lengths_inner checkPath marks rowLaw row_ae marks_ae atomChi)
variable {E : Row} {S : Bits}
open NonlinearEW.Positive (paste nonePicked row_step heatUnit planar_symm planar_heat
  heat_square halfHeat measurable_traceRow measurable_row_rest)
variable {w : ℕ → Plane} {σ d e : ℝ}
variable {F G : Path Plane → ℝ} {m : ℕ}
open NonlinearEW.Positive (zipRow row_prod row_prod_swap raw_row chi)
variable {ξ : ℝ}

def flatKernel (α β L t : ℝ) (x : Plane) :=
  maskedKernel (weight β 0 L) 0 (fun _ => 1) (atomChi .point (2-α) (β*L) t β) (t,x)

theorem flatKernel_nonneg (α β L t : ℝ) (x : Plane) (k : ℕ) (p : Path Plane) :
    0 ≤ flatKernel α β L t x k p :=
  mul_nonneg (Positive.chi_nonneg ..) ENNReal.toReal_nonneg

theorem flatKernel_explicit (ht : 0 ≤ t) (hp : descending k t (clockRow p))
    (α β L : ℝ) (x : Plane) :
    ENNReal.ofReal (flatKernel α β L t x k p) =
      ENNReal.ofReal (atomChi .point (2-α) (β*L) t β k p) *
        (visitWeight β 0 L k p * traceRow heat (fun _ => 1) k (t,x) (clockRow p) (placeRow p)) := by
  have hw (v : ℝ) : weight β 0 L v ≠ ∞ := by
    by_cases hv : v ∈ Ioc 0 L <;> simp [weight,hv]
  have he := heatProduct_finite (p:=p) hw (g:=fun _ => 1) (fun _ _ => ENNReal.one_ne_top)
    (t,x) ht (between_zero_iff.mpr hp)
  unfold flatKernel maskedKernel heatKernel atomChi
  rw [ENNReal.ofReal_mul (Positive.chi_nonneg ..),
    ENNReal.ofReal_toReal he,Positive.heatProduct_rows,Positive.band,indicator_of_mem hp]

def assemble (u v : Row) (w : ℕ → Plane) : Path Plane := zipRow u (zipRow w v)

theorem by_locations (α : ℝ) {f : Path Plane → ℝ≥0∞} (hm : Measurable f)
    (h : ∀ p, f p ≠ 0 → descending k t (clockRow p)) :
    (∫⁻ p, f p ∂simplex (intensity 2 α) k t) =
      ∫⁻ u, ∫⁻ v, ∫⁻ w, f (assemble u v w) ∂rowLaw volume k
        ∂rowLaw (levyMeasure α) k ∂rowLaw volume k := by
  have he : {p | before k t p}.indicator f = f := by
    funext p
    by_cases hp : f p = 0
    · simp [indicator,hp]
    exact indicator_of_mem (Positive.descending_before (h p hp)) _
  rw [simplex,← lintegral_indicator (measurable_before _ _),he,raw_row,intensity,row_prod _ hm]
  exact lintegral_congr fun u => row_prod_swap _ (by fun_prop)

private theorem integrate_fiber {W R : ℝ≥0∞}
    (hr : ENNReal.ofReal ξ ≤ R) (hu : descending k t u) (x : Plane) (S : Bits) :
    (∫⁻ w, ENNReal.ofReal ξ * (W * restart t x S k (t,x) u w)^2 ∂rowLaw volume k) ≤
      ∫⁻ w, W * restart t x S k (t,x) u w *
        (R * (W * traceRow heat (fun _ => 1) k (t,x) u w)) ∂rowLaw volume k := by
  have he (w : ℕ → Plane) :
      W * restart t x S k (t,x) u w * (R * (W * traceRow heat (fun _ => 1) k (t,x) u w)) =
        (R * W^2) * (traceRow heat (fun _ => 1) k (t,x) u w * restart t x S k (t,x) u w) := by ring
  have hm := Positive.traceRow_measurable (g:=fun _ => 1) measurable_const k (t,x) u
  simp_rw [he,mul_pow,← mul_assoc (ENNReal.ofReal ξ)]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by apply Measurable.mul hm; fun_prop)]
  exact mul_le_mul' (mul_le_mul' hr le_rfl) (gaussian_comparison hu x S)

theorem Witness.location (h : Witness α β L b t s x k F) (ht : 0 ≤ t) (u v : Row) :
    (∫⁻ w, ENNReal.ofReal (passRate (2-α) b ^ (k+1)) *
        ENNReal.ofReal (F (assemble u v w)) ^ 2 ∂rowLaw volume k) ≤
      ∫⁻ w, ENNReal.ofReal (F (assemble u v w)) *
        ENNReal.ofReal (flatKernel α β L t x k (assemble u v w)) ∂rowLaw volume k := by
  by_cases h₀ : ∃ w, F (assemble u v w) ≠ 0
  swap
  · push Not at h₀
    simp [h₀]
  obtain ⟨w,hw⟩ := h₀
  have hd : descending k t u := h.ordered _ hw
  have hr := ENNReal.ofReal_le_ofReal (h.valid _ hw).probability
  obtain ⟨S,hS⟩ := h.spatial
  have he (z : ℕ → Plane) :
      ENNReal.ofReal (F (assemble u v z)) = visitWeight β 0 L k (assemble u v w) *
        restart t x S k (t,x) u z :=
    hS _ hw _ (fun _ _ => ⟨rfl,rfl⟩)
  have hg (z : ℕ → Plane) :
      ENNReal.ofReal (flatKernel α β L t x k (assemble u v z)) =
        ENNReal.ofReal (atomChi .point (2-α) (β*L) t β k (assemble u v w)) *
          (visitWeight β 0 L k (assemble u v w) * traceRow heat (fun _ => 1) k (t,x) u z) :=
    flatKernel_explicit (p:=assemble u v z) ht hd _ _ _ _
  simp_rw [he,hg]
  exact integrate_fiber hr hd x S

end NonlinearEW.Ordered
