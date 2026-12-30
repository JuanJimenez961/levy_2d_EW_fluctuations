import NonlinearEW.OrderedNormalized
import NonlinearEW.PositiveFixedCap

/-!
# Signed estimates and uniform constants

A joint statement of the first-moment error and centered second
moment is stable under subtraction. This allows signed initial data
to be treated by their positive and negative parts on the same noise.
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

structure Estimate (P : Measure Ω) (Y X : Ω → ℝ) (u : ℝ) (err var : ℝ≥0∞) : Prop where
  meas : Measurable Y
  target : Measurable X
  square : MemLp Y 2 P
  mean : (∫ ω, Y ω ∂P) = u
  error : (∫⁻ ω, ‖Y ω - X ω‖ₑ ∂P) ≤ err
  variance : (∫⁻ ω, ‖Y ω - u‖ₑ ^ 2 ∂P) ≤ var

variable {X Y X' Y' : Ω → ℝ} {u v : ℝ} {err err' var var' : ℝ≥0∞}

lemma square_eq_variance (h : MemLp Y 2 P) (he : (∫ ω, Y ω ∂P) = u) :
    (∫ ω, Y ω ^ 2 ∂P) = (∫ ω, (Y ω - u) ^ 2 ∂P) + u^2 := by
  have hi := h.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hi' := hi.const_mul (2*u)
  have he' : (fun ω => (Y ω - u)^2) = fun ω => Y ω ^ 2 - 2*u * Y ω + u^2 :=
    funext fun ω => by ring
  have hi'' : Integrable (fun ω => Y ω ^ 2 - 2*u * Y ω) P := h.integrable_sq.sub hi'
  rw [he',integral_add hi'' (integrable_const _),
    integral_sub h.integrable_sq hi',integral_const_mul,he,integral_const,probReal_univ,one_smul]
  ring

omit [IsProbabilityMeasure P] in
lemma variance_real (h : MemLp Y 2 P)
    (hi : (∫⁻ ω, ‖Y ω - u‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal v) (hv : 0 ≤ v) :
    (∫ ω, (Y ω - u) ^ 2 ∂P) ≤ v := by
  have hm : AEStronglyMeasurable (fun ω => Y ω - u) P := h.aestronglyMeasurable.sub
    (aestronglyMeasurable_const (b:=u) : AEStronglyMeasurable (fun _ => u) P)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hm.pow 2)]
  refine ENNReal.toReal_le_of_le_ofReal hv (le_trans (le_of_eq ?_) hi)
  exact lintegral_congr fun ω => by rw [← eNorm_pow,Real.eNorm_eq_ofReal (sq_nonneg _)]

namespace Estimate

omit [IsProbabilityMeasure P] in
lemma mono (h : Estimate P Y X u err var) (he : err ≤ err') (hv : var ≤ var') :
    Estimate P Y X u err' var' :=
  ⟨h.meas,h.target,h.square,h.mean,h.error.trans he,h.variance.trans hv⟩

theorem sub (h : Estimate P Y X u err var) (h' : Estimate P Y' X' v err' var') :
    Estimate P (Y - Y') (X - X') (u-v) (err + err') (2 * (var + var')) := by
  refine ⟨h.meas.sub h'.meas,h.target.sub h'.target,h.square.sub h'.square,?_,?_,?_⟩
  · simp only [Pi.sub_apply]
    rw [integral_sub (h.square.integrable (by norm_num)) (h'.square.integrable (by norm_num)),
      h.mean,h'.mean]
  · refine le_trans ?_ (add_le_add h.error h'.error)
    have hm : Measurable (fun ω => Y ω - X ω) := h.meas.sub h.target
    rw [← lintegral_add_left hm.eNorm]
    refine lintegral_mono fun ω => ?_
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact eNorm_sub_le
  · refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add h.variance h'.variance))
    have hm : Measurable (fun ω => Y ω - u) := h.meas.sub measurable_const
    rw [← lintegral_add_left (hm.eNorm.pow_const (2:ℕ)),
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun ω => ?_
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact SecondSeries.norm_sub_sq _ _

theorem second (h : Estimate P Y X u err (ENNReal.ofReal v)) (hv : 0 ≤ v) :
    (∫ ω, Y ω ^ 2 ∂P) ≤ v + u^2 := by
  rw [square_eq_variance h.square h.mean]
  exact add_le_add_left (variance_real h.square h.variance hv) _

end Estimate
end NonlinearEW.Ordered
