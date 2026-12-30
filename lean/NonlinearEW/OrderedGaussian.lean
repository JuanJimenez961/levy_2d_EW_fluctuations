import NonlinearEW.OrderedRestart
import StablePAM.Moments.KernelMoment

/-!
# Comparing the Gaussian factors at a restart

If the previous point has heat variance σ at most the elapsed lag,
convolution up to the next visit has variance at most that visit's lag.
Multiplying by the restarted heat density then gives at least its
squared mass. The remaining normalized heat density has variance at
most the new lag, so the comparison iterates with no loss.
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

def edgeMass (d : ℝ) := heatUnit * ENNReal.ofReal d⁻¹

lemma heat_at_center (hd : 0 < d) (x : Plane) :
    heat d x x = ENNReal.ofReal ((2*Real.pi*d)⁻¹) := by
  rw [planar_heat hd]
  simp

lemma edgeMass_eq (hd : 0 < d) (x : Plane) :
    edgeMass d = heat (d+d) x x := by
  rw [heat_at_center (add_pos hd hd),edgeMass,heatUnit,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

lemma edgeMass_le (hd : 0 < d) (he : 0 < e) (hed : e ≤ d) (x : Plane) :
    edgeMass d ≤ heat (e+d) x x := by
  rw [edgeMass_eq hd x,heat_at_center (add_pos hd hd),heat_at_center (add_pos he hd)]
  gcongr

theorem centered_multiply (hd : 0 < d) (he : 0 < e) (x y : Plane) :
    heat e x y * heat d x y = heat (e+d) x x * heat (e*d/(e+d)) x y := by
  rw [planar_symm d x y,heat_mul_heat he hd x x y]
  have h : (fun i => (d*x i + e*x i)/(e+d)) = x := by
    funext i
    field_simp
    ring
  rw [h,planar_symm _ y x]

theorem edgeMass_square (hd : 0 < d) (x : Plane) :
    (∫⁻ y, heat d x y ^ 2) = edgeMass d := by
  simp_rw [heat_square hd,halfHeat]
  rw [lintegral_const_mul _ (by fun_prop),heat_lintegral_eq_one (by positivity),mul_one]
  rfl

/-- The two heat factors at an edge. The second starts either at the
preceding point z or at the observation point x. -/
def pairEdge (x : Plane) (δ D : ℝ) (reset : Bool) (z y : Plane) :=
  heat δ z y * heat (if reset then D else δ) (if reset then x else z) y

@[fun_prop] lemma measurable_pairEdge {A : Type} [MeasurableSpace A]
    (x : Plane) (δ D : ℝ) (reset : Bool) {z y : A → Plane} (hz : Measurable z)
    (hy : Measurable y) : Measurable fun a => pairEdge x δ D reset (z a) (y a) := by
  cases reset <;> simp [pairEdge] <;> fun_prop

theorem edge_propagates {δ D : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (h : σ + δ ≤ D)
    (x : Plane) (reset : Bool) :
    ∃ d ∈ Ioc 0 D, ∀ y,
      edgeMass (if reset then D else δ) * heat d x y ≤
        ∫⁻ z, heat σ x z * pairEdge x δ D reset z y := by
  cases reset
  · refine ⟨σ+δ/2,⟨by positivity,by linarith⟩,fun y => ?_⟩
    simp only [pairEdge,Bool.false_eq_true,↓reduceIte,← sq,heat_square hδ,halfHeat]
    simp_rw [mul_left_comm (heat σ x _) (heatUnit * _)]
    rw [lintegral_const_mul _ (by fun_prop),
      heat_chapman_kolmogorov hσ (by positivity)]
    exact le_rfl
  · have he := add_pos hσ hδ
    have hd := he.trans_le h
    refine ⟨(σ+δ)*D/(σ+δ+D),⟨by positivity,?_⟩,fun y => ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg D]
    simp only [pairEdge,↓reduceIte,← mul_assoc]
    rw [lintegral_mul_const _ (by fun_prop),heat_chapman_kolmogorov hσ hδ,
      centered_multiply hd he]
    exact mul_le_mul' (edgeMass_le hd he h x) le_rfl

theorem edge_step {δ D : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (h : σ + δ ≤ D)
    (x : Plane) (reset : Bool) {H : Plane → ℝ≥0∞} (hm : Measurable H) {C : ℝ≥0∞}
    (hH : ∀ d ∈ Ioc 0 D, C ≤ ∫⁻ y, heat d x y * H y) :
    edgeMass (if reset then D else δ) * C ≤
      ∫⁻ z, heat σ x z * ∫⁻ y, pairEdge x δ D reset z y * H y := by
  obtain ⟨d,hd,h₁⟩ := edge_propagates hδ hσ h x reset
  refine (mul_le_mul' le_rfl (hH d hd)).trans ?_
  have he (z : Plane) :
      heat σ x z * (∫⁻ y, pairEdge x δ D reset z y * H y) =
        ∫⁻ y, heat σ x z * (pairEdge x δ D reset z y * H y) :=
    (lintegral_const_mul _ (by fun_prop)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (by apply Measurable.aemeasurable; unfold uncurry; fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro y
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_le_mul' (h₁ y) le_rfl

end NonlinearEW.Ordered
