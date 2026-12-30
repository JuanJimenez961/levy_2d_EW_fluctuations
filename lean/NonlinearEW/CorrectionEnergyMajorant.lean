import NonlinearEW.CorrectionEnergyFormula

/-!
# An integrable envelope for the exponential representation

The inequality exp(−r) r ≤ 1 controls the delay arising from the
fluctuation scale without any lower bound on that scale.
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

lemma exp_loss (r : ℝ) : exp (-r) * r ≤ 1 := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos r),mul_one]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp r)

def budget := |log D.t| + 1

lemma budget_nonneg : 0 ≤ budget D := by unfold budget; positivity

include hα h₂ hβ hM in
lemma duration_le (ha : fluctScale α β ≤ 1) (hs : s ∈ Ioo 0 D.t)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    duration α β M s x y ≤ x+y + budget D := by
  have ht := sub_pos.mpr h₂
  have h₀ := fluctScale_pos hα h₂ hβ
  have hu := Real.rpow_le_one h₀.le ha ht.le
  have hp := Real.rpow_nonneg h₀.le (2-α)
  have hl : shift α β M s ≤ |log D.t| + -(log (fluctScale α β)*(2-α)) := by
    have hG := Real.log_nonpos (gap_pos h₂).le (gap_bound hα h₂).1
    have hv := (Real.log_le_log hs.1 hs.2.le).trans (le_abs_self _)
    have hm := log_nonneg hM
    have hh := mul_le_mul_of_nonneg_left
      (show log s + log (gap α) - 2 * log M ≤ |log D.t| by linarith) ht.le
    have hj := mul_le_mul_of_nonneg_right
      (show 2-α ≤ 1 by linarith) (abs_nonneg (log D.t))
    unfold shift
    linarith
  have hb : fluctScale α β ^ (2-α) * -(log (fluctScale α β)*(2-α)) ≤ 1 := by
    simpa only [neg_neg,Real.rpow_def_of_pos h₀] using exp_loss (-(log (fluctScale α β)*(2-α)))
  unfold duration
  rw [mul_max_of_nonneg _ _ hp,mul_zero]
  refine max_le (add_nonneg (add_nonneg hx hy) (budget_nonneg D)) ?_
  have he := mul_le_mul_of_nonneg_left (add_le_add_right hl (x+y)) hp
  have hf := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ x+y+|log D.t| by positivity)
  unfold budget
  linarith

lemma law_ae : ∀ᵐ p ∂law, 0 < p.2.1 ∧ 0 < p.2.2 := by
  have h : ∀ᵐ q ∂marks.prod marks, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae marks_ae).and
      (Measure.quasiMeasurePreserving_snd.ae marks_ae)
  exact Measure.quasiMeasurePreserving_snd.ae h

def shape (p : Triple) := D.phi p.1 ^ 2 * (p.2.1+p.2.2)
def majorant (p : Triple) := D.phi p.1 ^ 2 * (p.2.1+p.2.2 + budget D)

lemma phi_variance : (∫ q, D.phi q ^ 2) = (D.data.o.asTest.variance:ℝ) := by
  rw [← D.kernel]
  rfl

lemma shape_int : Integrable (shape D) law :=
  (phi_sq D).mul_prod ((marks_first.1.comp_fst marks).add (marks_first.1.comp_snd marks))

lemma majorant_int : Integrable (majorant D) law :=
  (phi_sq D).mul_prod (((marks_first.1.comp_fst marks).add
    (marks_first.1.comp_snd marks)).add (integrable_const (budget D)))

lemma shape_integral : (∫ p, shape D p ∂law) = 2 * (D.data.o.asTest.variance:ℝ) := by
  have hf : (∫ q, q.1 + q.2 ∂marks.prod marks) = (2:ℝ) := by
    have hi : Integrable (fun q => q.1 + q.2) (marks.prod marks) :=
      (marks_first.1.comp_fst marks).add (marks_first.1.comp_snd marks)
    rw [integral_prod _ hi]
    simp only [integral_add (integrable_const _) marks_first.1, marks_first.2,
      integral_const,probReal_univ,one_smul]
    rw [integral_add marks_first.1 (integrable_const _),marks_first.2]
    norm_num
  rw [law,show shape D = (fun p => D.phi p.1 ^2 * (p.2.1+p.2.2)) by rfl,
    integral_prod_mul (fun q => D.phi q ^ 2) (fun q : ℝ × ℝ => q.1+q.2),hf,phi_variance D,mul_comm]

include hα h₂ hβ hM in
lemma row_le (ha : fluctScale α β ≤ 1) (q : Triple)
    (hx : 0 ≤ q.2.1) (hy : 0 ≤ q.2.2) :
    row D α β M false q ≤ majorant D q := by
  by_cases hs : q.1.1 ∈ Ioo 0 D.t
  · simp only [row, multiplier, Bool.false_eq_true, ↓reduceIte, one_mul,majorant]
    exact mul_le_mul_of_nonneg_left (duration_le D hα h₂ hβ hM ha hs hx hy) (sq_nonneg _)
  · simp [row,majorant,Flat.Probe.phi,hs]

include hα h₂ hβ hM in
lemma row_int (ha : fluctScale α β ≤ 1) : Integrable (row D α β M false) law := by
  apply (majorant_int D).mono' (row_meas D _ _ _ _).aestronglyMeasurable
  filter_upwards [law_ae] with p hp
  rw [Real.norm_of_nonneg (row_nn D hα h₂ hβ hM false p)]
  exact row_le D hα h₂ hβ hM ha p hp.1.le hp.2.le

end EnergyChange
end NonlinearEW.Sharp.Expansion
