import NonlinearEW.CorrectionEnergyKept
import NonlinearEW.PositiveMemoryless

/-!
# Weighted pair energy

In exponential variables an extra normalized mark contributes
M exp(−x/τ). Its first moment is at most Mτ, and multiplying by x
also gives a pointwise upper bound Mτ.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile
variable {α β a b p τ C M u v s : ℝ} (D : Flat.Probe)
variable (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M)
open Real
open NonlinearEW.Positive (marks marks_ae marks_rpow fromLog fromLog_pos fromLog_vertical
  sizes sizes_dilation sizes_integral logarithmic_size)
namespace EnergyChange

def decay (τ x : ℝ) := exp (-(x/τ))

lemma decay_int (ht : 0 < τ) : Integrable (decay τ) marks := by
  apply (integrable_const (μ:=marks) (1:ℝ)).mono'
    (show Measurable (decay τ) by unfold decay; fun_prop).aestronglyMeasurable
  filter_upwards [marks_ae] with x hx
  rw [decay,Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (div_pos hx ht).le

lemma decay_integral (ht : 0 < τ) : (∫ x, decay τ x ∂marks) ≤ τ := by
  have hl := Positive.marks_laplace ht (add_pos ht zero_lt_one)
  simp only [add_sub_cancel_left,mul_one] at hl
  change (∫⁻ x, ENNReal.ofReal (decay τ x) ∂marks) = ENNReal.ofReal (τ/(τ+1)) at hl
  rw [integral_eq_lintegral_of_nonneg_ae (f:=decay τ)
    (ae_of_all _ fun _ => (exp_pos _).le) (decay_int ht).aestronglyMeasurable,
    hl,ENNReal.toReal_ofReal (by positivity)]
  exact div_le_self ht.le (le_add_of_nonneg_left ht.le)

lemma decay_x (ht : 0 < τ) (x : ℝ) : decay τ x * x ≤ τ := by
  rw [← div_le_one ht,decay,mul_div_assoc]
  exact exp_loss _

def envelope (τ : ℝ) (q : ℝ × ℝ) :=
  2*τ + decay τ q.1 * (q.2 + budget D) + (q.1 + budget D) * decay τ q.2

lemma envelope_le (ht : 0 < τ) (q : ℝ × ℝ) :
    (decay τ q.1 + decay τ q.2) * (q.1+q.2 + budget D) ≤ envelope D τ q := by
  unfold envelope
  linarith [decay_x ht q.1, decay_x ht q.2]

lemma envelope_int (ht : 0 < τ) : Integrable (envelope D τ) (marks.prod marks) := by
  have hi := marks_first.1.add (integrable_const (budget D))
  exact ((integrable_const (2*τ)).add ((decay_int ht).mul_prod hi)).add (hi.mul_prod (decay_int ht))

lemma envelope_integral (ht : 0 < τ) :
    (∫ q, envelope D τ q ∂marks.prod marks) ≤ (4+2*budget D)*τ := by
  have hi : Integrable (fun x => x + budget D) marks :=
    marks_first.1.add (integrable_const (budget D))
  have h₁ := (decay_int ht).mul_prod hi
  have h₂ := hi.mul_prod (decay_int ht)
  have h₃ : Integrable (fun q => 2*τ + decay τ q.1 * (q.2 + budget D)) (marks.prod marks) :=
    (integrable_const _).add h₁
  unfold envelope
  rw [integral_add h₃ h₂,integral_add (integrable_const _) h₁,
    integral_prod_mul (decay τ) (fun x => x + budget D),
    integral_prod_mul (fun x => x + budget D) (decay τ),
    integral_add marks_first.1 (integrable_const _), marks_first.2]
  simp only [integral_const,probReal_univ,one_smul]
  have hB := add_nonneg zero_le_one (budget_nonneg D)
  linarith [mul_le_mul_of_nonneg_right (decay_integral ht) hB]

include hα h₂ hβ hM in
lemma weighted_row_le (ha : fluctScale α β ≤ 1) (q : Triple)
    (hx : 0 ≤ q.2.1) (hy : 0 ≤ q.2.2) :
    row D α β M true q ≤ D.phi q.1 ^ 2 * (M * envelope D (2-α) q.2) := by
  have ht := sub_pos.mpr h₂
  have hm := zero_lt_one.trans_le hM
  have hd : 0 ≤ decay (2-α) q.2.1 + decay (2-α) q.2.2 :=
    add_nonneg (exp_pos _).le (exp_pos _).le
  calc
    _ = M * (decay (2-α) q.2.1 + decay (2-α) q.2.2) * row D α β M false q := by
      simp only [row, multiplier,decay,fromLog,Bool.false_eq_true,↓reduceIte,one_mul]
      ring
    _ ≤ M * (decay (2-α) q.2.1 + decay (2-α) q.2.2) * majorant D q :=
      mul_le_mul_of_nonneg_left (row_le D hα h₂ hβ hM ha q hx hy) (mul_nonneg hm.le hd)
    _ = D.phi q.1 ^ 2 * (M *
        ((decay (2-α) q.2.1 + decay (2-α) q.2.2) * (q.2.1+q.2.2 + budget D))) := by
      unfold majorant
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (envelope_le D ht q.2) hm.le) (sq_nonneg _)

include hα h₂ hβ hM in
lemma weighted_row_integral (ha : fluctScale α β ≤ 1) :
    (∫ q, row D α β M true q ∂law) ≤
      (D.data.o.asTest.variance:ℝ) * (M * ((4+2*budget D)*(2-α))) := by
  have ht := sub_pos.mpr h₂
  have hm := zero_lt_one.trans_le hM
  have hi := (phi_sq D).mul_prod ((envelope_int D ht).const_mul M)
  refine (integral_mono_of_nonneg
    (ae_of_all law (row_nn D hα h₂ hβ hM true)) hi ?_).trans ?_
  · filter_upwards [law_ae] with q hq
    exact weighted_row_le D hα h₂ hβ hM ha q hq.1.le hq.2.le
  · rw [law,integral_prod_mul (fun p => D.phi p ^ 2) (fun p => M * envelope D (2-α) p),
      phi_variance D,integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (envelope_integral D ht) hm.le) (by positivity)

end EnergyChange
end NonlinearEW.Sharp.Expansion
