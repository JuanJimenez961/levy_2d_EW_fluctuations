import NonlinearEW.OrderedBridge
import NonlinearEW.OrderedApprox
import NonlinearEW.PositiveBridgeEnergy

/-!
# Two fixed endpoints and normalization by the free heat kernel

The positive transition density and the square-integrable approximation
use the same normalization. All deterministic heat factors cancel from
their comparison and from the centered second moment.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
open NonlinearEW.White (Profile marks markInfo above)
open NonlinearEW.Positive (Ends atomChi atomChi_mask atomChi_zero minimumCap badConstant signedFactor)
attribute [local irreducible] sol masked maskedSpatial
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
  {α β s t a b c L T κ G : ℝ} {g : ℝ × (Fin 2 → ℝ) → ℝ≥0∞}
  {φ : (Fin 2 → ℝ) → ℝ} {q : ℝ × (Fin 2 → ℝ)}
  {e : Ends}
open NonlinearEW.Positive (SpatialEnds zParam radius enlargedU enlargedC C)
variable {B : ℝ≥0∞}
variable {x y : Fin 2 → ℝ}

lemma heat_finite (t : ℝ) (x y : Fin 2 → ℝ) : heat t x y ≠ ∞ := ENNReal.ofReal_ne_top

lemma heat_real_pos (ht : 0 < t) (x y : Fin 2 → ℝ) : 0 < (heat t x y).toReal :=
  ENNReal.toReal_pos (heat_ne_zero ht x y) (heat_finite _ _ _)

omit [IsProbabilityMeasure P] in
lemma normalized_power {F : Ω → ℝ} {n : ℕ} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞)
    (hi : (∫⁻ ω, ‖F ω‖ₑ ^ n ∂P) ≤ r^n * B) :
    (∫⁻ ω, ‖F ω / r.toReal‖ₑ ^ n ∂P) ≤ B := by
  have he : r.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hr,hr'⟩
  have hi' : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr
  simp only [div_eq_mul_inv,eNorm_mul,eNorm_inv he,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hr',mul_pow]
  rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top hi')]
  refine (mul_le_mul' hi le_rfl).trans_eq ?_
  rw [mul_comm _ B,mul_assoc,← mul_pow,ENNReal.mul_inv_cancel hr hr',one_pow,mul_one]

omit [IsProbabilityMeasure P] in
lemma normalized_error {F H : Ω → ℝ} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞)
    (hi : (∫⁻ ω, ‖F ω - H ω‖ₑ ∂P) ≤ r * B) :
    (∫⁻ ω, ‖F ω / r.toReal - H ω / r.toReal‖ₑ ∂P) ≤ B := by
  simpa only [pow_one,sub_div] using normalized_power (F:=fun ω => F ω - H ω) (P:=P)
    (n:=1) (B:=B) hr hr' (by simpa only [pow_one] using hi)

omit [IsProbabilityMeasure P] in
lemma normalized_variance {F : Ω → ℝ} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞)
    (hi : (∫⁻ ω, ‖F ω - r.toReal‖ₑ ^ 2 ∂P) ≤ r^2 * B) :
    (∫⁻ ω, ‖F ω / r.toReal - 1‖ₑ ^ 2 ∂P) ≤ B := by
  have he : r.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hr,hr'⟩
  simpa only [sub_div,div_self he] using normalized_power
    (F:=fun ω => F ω - r.toReal) hr hr' hi

theorem ratio_mean (hN : SatisfiesMecke N P (intensity 2 α))
    (ha : 1 < α) (ha' : α < 2) (hβ : 0 ≤ β) (y : Fin 2 → ℝ) (hq : s < q.1) :
    (∫ ω, ratio N α β s y q ω ∂P) = 1 := by
  unfold ratio
  rw [integral_div,kernel_mean hN ha ha' hβ y hq.le,div_self
    (heat_real_pos (sub_pos.mpr hq) _ _).ne']

namespace AdmissibleData

theorem bridgeSeries (h : AdmissibleData α β L t T κ G) (x y : Fin 2 → ℝ) :
    SecondSeries (intensity 2 α) t
      (maskedKernel (weight β 0 L) 0 (kprof heat 0 y) (atomChi .bridge (2-α) (β*L) t β) (t,x)) :=
  NonlinearEW.Positive.bridge_second (zero_lt_one.trans h.alpha).le h.upper
    h.coupling le_rfl h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator x y

def bridge (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (x y : Fin 2 → ℝ) (ω : Ω) :=
  (h.bridgeSeries x y).value hN ω / (heat t x y).toReal

theorem bridge_approx (h : AdmissibleData α β L t T κ G)
    (hN : SatisfiesMecke N P (intensity 2 α)) (x y : Fin 2 → ℝ) :
    Measurable (h.bridge hN x y) ∧ MemLp (h.bridge hN x y) 2 P ∧
    (∫ ω, h.bridge hN x y ω ∂P) = 1 ∧
    (∫⁻ ω, ‖h.bridge hN x y ω - ratio N α β 0 y (t,x) ω‖ₑ ∂P) ≤
      ENNReal.ofReal (approximationRate .bridge α κ (β*L) T) ∧
    (∫⁻ ω, ‖h.bridge hN x y ω - 1‖ₑ ^ 2 ∂P) ≤
      ENNReal.ofReal ((enlargedU (zParam κ (β*L) (2-α)) (T*(2-α))) ^ 2 - 1) := by
  have h₂ := h.bridgeSeries x y
  have hr := heat_ne_zero h.pos x y
  have hr' := heat_finite t x y
  refine ⟨(h₂.measurable_value hN).div_const _,?_,?_,?_,?_⟩
  · unfold bridge
    simpa only [div_eq_mul_inv] using
      (h₂.value_memLp hN).mul_const (heat t x y).toReal⁻¹
  · unfold bridge
    rw [integral_div,point_mean hN .bridge x h₂,kprof,sub_zero,
      div_self (heat_real_pos h.pos _ _).ne']
  · have he := h.point_bound hN (g:=kprof heat 0 y) (isHarmonic_heat 0 y)
      (fun _ _ => ENNReal.ofReal_ne_top) .bridge x h₂
    have hr₁ : kprof heat 0 y (t,x) = heat t x y := by simp only [kprof,sub_zero]
    rw [hr₁] at he
    unfold bridge ratio
    simp only [sub_zero]
    exact normalized_error hr hr' he
  · refine normalized_variance hr hr' ?_
    have he := h₂.variance_enorm hN
    simp only [maskedKernel,atomChi_zero,one_mul,heatKernel,heatProduct,kprof,sub_zero] at he
    refine he.trans_le ?_
    exact NonlinearEW.Positive.bridge_kernel_sum (zero_lt_one.trans h.alpha).le h.upper
      h.coupling le_rfl h.size h.pos h.horizon h.scale h.lambda.le h.inside h.denominator x y

end AdmissibleData
end NonlinearEW.Ordered
