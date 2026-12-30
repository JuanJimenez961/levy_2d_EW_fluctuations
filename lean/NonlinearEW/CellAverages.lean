import NonlinearEW.CellPassage
import NonlinearEW.Flat

/-!
# From pointwise L¹ convergence to convergence of integrals

Nonnegativity and unit mean give an integrable bound for every fixed spatial
weight in L¹. No uniform moment strictly above one is required.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Cells


open White
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

structure UnitField (P : Measure Ω) where
  val : Space 2 × Ω → ℝ
  meas : Measurable val
  nn : ∀ q, 0 ≤ val q
  int : ∀ x, Integrable (fun ω => val (x,ω)) P
  mean : ∀ x, ∫ ω, val (x,ω) ∂P = 1

namespace UnitField
variable (X : UnitField P) (h : Space 2 → ℝ)

def prod (u : Space 2 × Ω) := h u.1 * X.val u
def test (ω : Ω) := ∫ x, X.prod h (x,ω)

omit [IsProbabilityMeasure P] in
lemma prod_meas (hm : Measurable h) : Measurable (X.prod h) :=
  (hm.comp measurable_fst).mul X.meas

omit [IsProbabilityMeasure P] in
lemma first (x : Space 2) : ∫⁻ ω, ‖X.prod h (x,ω)‖ₑ ∂P = ‖h x‖ₑ := by
  have hv := ofReal_integral_eq_lintegral_ofReal (X.int x)
    (ae_of_all _ fun ω => X.nn (x,ω))
  rw [X.mean x,ENNReal.ofReal_one] at hv
  simp only [prod,eNorm_mul,Real.eNorm_eq_ofReal (X.nn _)]
  rw [lintegral_const_mul' _ _ eNorm_ne_top,← hv,mul_one]

lemma prod_integrable (hm : Measurable h) (hi : Integrable h) :
    Integrable (X.prod h) (volume.prod P) :=
  (spatial_bound (X.prod_meas h hm) hi ENNReal.one_ne_top (fun x => by rw [X.first,mul_one])).1

lemma tested (hm : Measurable h) (hi : Integrable h) :
    Integrable (X.test h) P ∧ ∫ ω, X.test h ω ∂P = ∫ x, h x := by
  have hv := X.prod_integrable h hm hi
  refine ⟨hv.integral_prod_right,?_⟩
  unfold test
  rw [← integral_integral_swap (f:=fun x ω => X.prod h (x,ω)) hv]
  simp only [prod,integral_const_mul,X.mean,mul_one]

lemma averaging {Y : ℕ → UnitField P} (hm : Measurable h) (hi : Integrable h)
    (he : ∀ x, Tendsto (fun n => eLpNorm (fun ω => (Y n).val (x,ω) - X.val (x,ω)) 1 P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => (Y n).test h) atTop (X.test h) := by
  let D := fun n => (Y n).prod h - X.prod h
  let R := fun n x => ∫⁻ ω, ‖D n (x,ω)‖ₑ ∂P
  have hD (n) : Measurable (D n) := ((Y n).prod_meas h hm).sub (X.prod_meas h hm)
  have hR (n) (x) : R n x ≤ ‖h x‖ₑ * 2 := by
    have hy : Measurable (fun ω => (Y n).prod h (x,ω)) :=
      ((Y n).prod_meas h hm).comp (measurable_const.prodMk measurable_id)
    refine (lintegral_mono (f:=fun ω => ‖D n (x,ω)‖ₑ)
      (g:=fun ω => ‖(Y n).prod h (x,ω)‖ₑ+‖X.prod h (x,ω)‖ₑ) (fun _ => eNorm_sub_le)).trans ?_
    rw [lintegral_add_left hy.eNorm, first, first, mul_two]
  have ht (x) : Tendsto (fun n => R n x) atTop (𝓝 0) := by
    have hx := ENNReal.Tendsto.const_mul (he x) (a:=‖h x‖ₑ) (Or.inr eNorm_ne_top)
    rw [mul_zero] at hx
    apply hx.congr
    intro n
    have hv : Integrable (fun ω => (Y n).val (x,ω) - X.val (x,ω)) P :=
      ((Y n).int x).sub (X.int x)
    rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
      ← lintegral_const_mul' _ _ eNorm_ne_top]
    simp only [R,D,Pi.sub_apply,prod,← mul_sub,eNorm_mul]
  have hw := tendsto_lintegral_of_dominated_convergence (μ:=volume) (F:=R) (f:=fun _ => 0)
    (fun x => ‖h x‖ₑ * 2) (fun k => (hD k).eNorm.lintegral_prod_right')
    (fun k => ae_of_all _ (hR k))
    (by rw [lintegral_mul_const' _ _ ENNReal.ofNat_ne_top]; exact ENNReal.mul_ne_top hi.2.ne ENNReal.ofNat_ne_top)
    (ae_of_all _ ht)
  rw [lintegral_zero] at hw
  apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => zero_le) ?_
  intro n
  have hm' := ((Y n).tested h hm hi).1.sub (X.tested h hm hi).1
  change eLpNorm ((Y n).test h - X.test h) 1 P ≤ ∫⁻ x, ∫⁻ ω, ‖D n (x,ω)‖ₑ ∂P
  rw [eLpNorm_one_eq_lintegral_eNorm hm'.aestronglyMeasurable,
    lintegral_lintegral_swap (f:=fun x ω => ‖D n (x,ω)‖ₑ) (hD n).eNorm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [((Y n).prod_integrable h hm hi).prod_left_ae,
    (X.prod_integrable h hm hi).prod_left_ae] with ω iy ix
  have he' := eNorm_integral_le_lintegral_eNorm (μ:=volume) (fun x => D n (x,ω))
  simp only [D,Pi.sub_apply,integral_sub iy ix] at he'
  exact he'

end UnitField

end NonlinearEW.Cells
