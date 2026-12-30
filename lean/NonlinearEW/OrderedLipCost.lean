import NonlinearEW.OrderedMildPoint

/-!
# Wasserstein estimates for products on different probability spaces

One-coordinate replacements are carried out directly on Lipschitz
expectations. The Lipschitz constant of the averaged test is controlled
by the first absolute moment of the other factor.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive.Normal (v q Centered v_nn q_nn target)
open IndependentArray (logLaw)
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Ω → ℝ} {W Z : Ξ → ℝ} {f : ℝ → ℝ} {A B c d e : ℝ}

def LipCost (P : Measure Ω) (X : Ω → ℝ) (Q : Measure Ξ) (Z : Ξ → ℝ) (c : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, LipschitzWith 1 f → |(∫ ω, f (X ω) ∂P) - (∫ ξ, f (Z ξ) ∂Q)| ≤ c

namespace LipCost

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma mono (h : LipCost P X Q Z c) (he : c ≤ d) : LipCost P X Q Z d :=
  fun _ hf => (h _ hf).trans he

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma test (h : LipCost P X Q Z c)
    (hA : 0 < A) (hf : ∀ x y, |f x-f y| ≤ A*|x-y|) :
    |(∫ ω, f (X ω) ∂P) - (∫ ξ, f (Z ξ) ∂Q)| ≤ A*c := by
  have hl : LipschitzWith 1 (fun x => f x/A) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hA,NNReal.coe_one,one_mul,
      div_le_iff₀ hA,mul_comm _ A]
    exact hf x y
  have hi := h _ hl
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hA,div_le_iff₀ hA,mul_comm _ A]
    at hi
  exact hi

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma scale (h : LipCost P X Q Z c) (hA : 0 < A) :
    LipCost P (fun ω => A*X ω) Q (fun ξ => A*Z ξ) (A*c) := by
  intro f hf
  exact h.test (f:=fun x => f (A*x)) hA fun x y =>
    (Stein.lip hf _ _).trans_eq (by rw [← mul_sub,abs_mul,abs_of_pos hA])

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma translate (h : LipCost P X Q Z c) (a : ℝ) :
    LipCost P (fun ω => a+X ω) Q (fun ξ => a+Z ξ) c := by
  intro f hf
  apply h (fun x => f (a+x))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,add_sub_add_left_eq_sub] using
    Stein.lip hf (a+x) (a+y)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma trans {Δ : Type*} [MeasurableSpace Δ] {R : Measure Δ} {U : Δ → ℝ}
    (h : LipCost P X Q Z c) (h' : LipCost Q Z R U d) : LipCost P X R U (c+d) := by
  intro f hf
  exact (abs_sub_le _ _ _).trans (add_le_add (h f hf) (h' f hf))

lemma wasserstein (h : LipCost P X Q Z c) (hx : Measurable X) (hz : Measurable Z)
    (hx' : Integrable X P) (hz' : Integrable Z Q) :
    wassersteinOne (P.map X) (Q.map Z) ≤ ENNReal.ofReal c := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  apply wassersteinOne_le_of_lipschitz
    ((integrable_map_measure measurable_id.aestronglyMeasurable hx.aemeasurable).mpr hx')
    ((integrable_map_measure measurable_id.aestronglyMeasurable hz.aemeasurable).mpr hz')
  intro f hf
  rw [integral_map hx.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map hz.aemeasurable hf.continuous.aestronglyMeasurable]
  exact h f hf

lemma iterated (h : IndepFun X Y P) (hx : Measurable X) (hy : Measurable Y)
    (hx' : Integrable X P) (hy' : Integrable Y P) (hf : LipschitzWith 1 f) :
    (∫ ω, f (X ω*Y ω) ∂P) = ∫ ω, ∫ ω', f (X ω*Y ω') ∂P ∂P := by
  let F (z : ℝ × ℝ) := f (z.1*z.2)
  have hm : Measurable F := hf.continuous.measurable.comp (measurable_fst.mul measurable_snd)
  have he := integral_map (μ:=P) (hx.prodMk hy).aemeasurable hm.aestronglyMeasurable
  rw [h.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    Measure.map_prod_map _ _ hx hy,
    integral_map (hx.prodMap hy).aemeasurable hm.aestronglyMeasurable] at he
  exact he.symm.trans (integral_prod _ (Stein.lip_int hf (hx'.mul_prod hy')))

lemma average_lip (hf : LipschitzWith 1 f) (hx : Integrable X P)
    (hA : (∫ ω, |X ω| ∂P) ≤ A) (x y : ℝ) :
    |(∫ ω, f (x*X ω) ∂P) - (∫ ω, f (y*X ω) ∂P)| ≤ A*|x-y| := by
  refine (Positive.Normal.lip_diff (hx.const_mul x) (hx.const_mul y) hf).trans ?_
  simp_rw [← sub_mul,abs_mul,integral_const_mul]
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)

lemma multiply (h₁ : LipCost P X Q W c) (h₂ : LipCost P Y Q Z d)
    (hxy : IndepFun X Y P) (hwz : IndepFun W Z Q)
    (hx : Measurable X) (hy : Measurable Y) (hw : Measurable W) (hz : Measurable Z)
    (hx' : Integrable X P) (hy' : Integrable Y P) (hw' : Integrable W Q) (hz' : Integrable Z Q)
    (hA : 0 < A) (hB : 0 < B)
    (hY : (∫ ω, |Y ω| ∂P) ≤ A) (hW : (∫ ξ, |W ξ| ∂Q) ≤ B) :
    LipCost P (X*Y) Q (W*Z) (A*c+B*d) := by
  intro f hf
  simp only [Pi.mul_apply]
  rw [iterated hxy hx hy hx' hy' hf,iterated hwz hw hz hw' hz' hf]
  refine (abs_sub_le _ (∫ ξ, ∫ ω, f (W ξ*Y ω) ∂P ∂Q) _).trans (add_le_add
    (h₁.test (f:=fun x => ∫ ω, f (x*Y ω) ∂P) hA (average_lip hf hy' hY)) ?_)
  rw [integral_integral_swap (f:=fun ξ ω => f (W ξ*Y ω)) (Stein.lip_int hf (hw'.mul_prod hy')),
    integral_integral_swap (f:=fun ξ ξ' => f (W ξ*Z ξ')) (Stein.lip_int hf (hw'.mul_prod hz'))]
  simp_rw [mul_comm (W _)]
  exact h₂.test (f:=fun y => ∫ ξ, f (y*W ξ) ∂Q) hB (average_lip hf hw' hW)

end LipCost
end Rate
end NonlinearEW.Ordered
