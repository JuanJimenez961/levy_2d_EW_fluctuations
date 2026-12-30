import NonlinearEW.ExpansionMixed
import NonlinearEW.SharpUpper

/-! Integration of the expansion error with separate estimates for each order. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f d e : ℝ → ℝ} {p C t A B D₂ D₄ L : ℝ} {Y J S Z : Ω → ℝ}

def error (P : Measure Ω) (f d e : ℝ → ℝ) (Y J Z : Ω → ℝ) :=
  (∫ ω, f (Y ω) ∂P) - (∫ ω, f (J ω) ∂P) - (∫ ω, Z ω*d (J ω) ∂P) -
    ∫ ω, (Z ω)^2/2*e (J ω) ∂P

omit [IsProbabilityMeasure P] in
lemma rest_bound (h : Smooth f d e C) (hp : 1 < p) (hp' : p ≤ 2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (hA : Power P p (fun ω => Y ω-J ω-S ω) A)
    (hB : Power P p S B)
    (hL : Integrable (fun ω => |S ω-Z ω|) P) (hL' : ∫ ω, |S ω-Z ω| ∂P ≤ L)
    (h₂ : Integrable (fun ω => Z ω^2) P) (h₂' : ∫ ω, Z ω^2 ∂P ≤ D₂)
    (h₄ : Integrable (fun ω => Z ω^4) P) (h₄' : ∫ ω, Z ω^4 ∂P ≤ D₄) :
    t * |∫ ω, rest f d e (Y ω) (J ω) (Z ω) (Y ω-J ω-S ω) ∂P| ≤
      C*(4*A+2*t^2*B+t*L+t^2*D₂+D₄) := by
  let V := fun ω => (4:ℝ) * |Y ω-J ω-S ω|^p
  let W := fun ω => 2*t^2 * |S ω|^p
  let H := fun ω => t * |S ω-Z ω|
  let K := fun ω => t^2 * (Z ω)^2
  have hV : Integrable V P := hA.integ.const_mul _
  have hW : Integrable W P := hB.integ.const_mul _
  have hH : Integrable H P := hL.const_mul _
  have hK : Integrable K P := h₂.const_mul _
  have h₁ : Integrable (fun ω => V ω + W ω) P := hV.add hW
  have h₃ : Integrable (fun ω => V ω + W ω + H ω) P := h₁.add hH
  have h₅ : Integrable (fun ω => V ω + W ω + H ω + K ω) P := h₃.add hK
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht.le).trans ?_
  rw [←integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun ω => mul_nonneg ht.le (abs_nonneg _)))
    ((h₅.add h₄).const_mul C) (ae_of_all _ (fun ω =>
      point_bound h hp hp' ht ht' (Y ω) (J ω) (S ω) (Z ω)))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add h₅ h₄,integral_add h₃ hK,integral_add h₁ hH,
    integral_add hV hW]
  unfold V W H K
  simp only [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ h.nn
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hA.bound (by norm_num))
    (mul_le_mul_of_nonneg_left hB.bound (by positivity)))
    (mul_le_mul_of_nonneg_left hL' ht.le))
    (mul_le_mul_of_nonneg_left h₂' (by positivity))) h₄'


lemma error_eq (h : Smooth f d e C) (hf : ∀ x, |f x| ≤ C)
    (hy : Integrable Y P) (hj : Integrable J P)
    (hs : Integrable S P) (hz : Integrable Z P)
    (h₂ : Integrable (fun ω => Z ω^2) P) :
    error P f d e Y J Z - (∫ ω, (Y ω-J ω-S ω)*d (J ω) ∂P) =
      ∫ ω, rest f d e (Y ω) (J ω) (Z ω) (Y ω-J ω-S ω) ∂P := by
  have fm := (continuous_iff_continuousAt.mpr (fun x => (h.first x).continuousAt)).measurable
  have dm := (continuous_iff_continuousAt.mpr (fun x => (h.second x).continuousAt)).measurable
  have he : LipschitzWith (Real.toNNReal C) e := LipschitzWith.of_dist_le_mul
    (by simpa only [Real.dist_eq,Real.coe_toNNReal C h.nn] using h.lip)
  have em := he.continuous.measurable
  have h₀ (U : Ω → ℝ) (hu : Integrable U P) : Integrable (fun ω => f (U ω)) P :=
    (integrable_const C).mono' (fm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs];exact hf _))
  have h₁ (U : Ω → ℝ) (hu : Integrable U P) : Integrable (fun ω => U ω*d (J ω)) P :=
    hu.mul_bdd (dm.comp_aemeasurable hj.aemeasurable).aestronglyMeasurable
      (c:=C) (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs];exact h.bd _))
  have h₃ : Integrable (fun ω => Z ω^2/2*e (J ω)) P :=
    (h₂.div_const 2).mul_bdd (em.comp_aemeasurable hj.aemeasurable).aestronglyMeasurable
      (c:=C) (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs];exact h.be _))
  have h₄ : Integrable (fun ω => f (Y ω)-f (J ω)) P := (h₀ _ hy).sub (h₀ _ hj)
  have h₅ : Integrable (fun ω => f (Y ω)-f (J ω)-Z ω*d (J ω)) P := h₄.sub (h₁ _ hz)
  have h₆ : Integrable (fun ω => f (Y ω)-f (J ω)-Z ω*d (J ω)-Z ω^2/2*e (J ω)) P :=
    h₅.sub h₃
  unfold error rest
  rw [integral_sub h₆ (h₁ (fun ω => Y ω-J ω-S ω) ((hy.sub hj).sub hs)),
    integral_sub h₅ h₃,integral_sub h₄ (h₁ _ hz),integral_sub (h₀ _ hy) (h₀ _ hj)]

end NonlinearEW.Sharp.Expansion
