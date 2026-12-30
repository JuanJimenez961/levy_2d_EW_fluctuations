import NonlinearEW.SteinFactors
import Mathlib.Probability.Independence.Integration

/-!
# Centered variables with four moments

The finite sum estimate in this module does not use independence.
It will be used for the different orders in a single time block.
-/
open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive.Normal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {ι : Type*} {Z : ι → Ω → ℝ} {f : ℝ → ℝ} {ε : ℝ}

def v (P : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ^ 2 ∂P
def q (P : Measure Ω) (X : Ω → ℝ) := ∫ ω, X ω ^ 4 ∂P

omit [IsProbabilityMeasure P] in
theorem v_nn (P : Measure Ω) (X : Ω → ℝ) : 0 ≤ v P X :=
  integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure P] in
theorem q_nn (P : Measure Ω) (X : Ω → ℝ) : 0 ≤ q P X :=
  integral_nonneg fun _ => by positivity

structure Centered (P : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  zero : (∫ ω, X ω ∂P) = 0
  fourth : Integrable (fun ω => X ω ^ 4) P

theorem fourth_add (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h' := pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith [sq_nonneg (x^2-y^2)]

namespace Centered

omit [IsProbabilityMeasure P] in
theorem from_lintegral (hm : Measurable X) (h0 : (∫ ω, X ω ∂P) = 0)
    (hf : (∫⁻ ω, ‖X ω‖ₑ ^ 4 ∂P) ≠ ∞) : Centered P X := by
  refine ⟨hm,h0,(hm.pow_const (4:ℕ)).aestronglyMeasurable,?_⟩
  simp_rw [← eNorm_pow] at hf
  exact hf.lt_top

theorem power (h : Centered P X) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => X ω ^ k) P := by
  refine ((integrable_const (1:ℝ)).add h.fourth).mono'
    ((h.meas.pow_const k).aestronglyMeasurable) (ae_of_all _ ?_)
  intro ω
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_pow]
  by_cases ha : |X ω| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity))
  · refine (pow_le_pow_right₀ (le_of_not_ge ha) hk).trans ?_
    rw [← abs_pow,abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left zero_le_one

theorem int (h : Centered P X) : Integrable X P := by
  simpa using h.power 1 (by decide)

theorem second (h : Centered P X) : Integrable (fun ω => X ω ^ 2) P := h.power 2 (by decide)

theorem third (h : Centered P X) : Integrable (fun ω => X ω ^ 3) P := h.power 3 (by decide)

omit [IsProbabilityMeasure P] in
theorem fourth_real (h : Centered P X) :
    ENNReal.ofReal (q P X) = ∫⁻ ω, ‖X ω‖ₑ ^ 4 ∂P := by
  rw [q,ofReal_integral_eq_lintegral_ofReal h.fourth (ae_of_all _ fun _ => by positivity)]
  exact lintegral_congr fun ω => by rw [← eNorm_pow,Real.eNorm_eq_ofReal (by positivity)]

theorem second_real (h : Centered P X) :
    ENNReal.ofReal (v P X) = ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P := by
  rw [v,ofReal_integral_eq_lintegral_ofReal h.second (ae_of_all _ fun _ => by positivity)]
  exact lintegral_congr fun ω => by rw [← eNorm_pow,Real.eNorm_eq_ofReal (by positivity)]

theorem add (h : Centered P X) (g : Centered P Y) : Centered P (fun ω => X ω + Y ω) := by
  refine ⟨h.meas.add g.meas,?_,?_⟩
  · rw [integral_add h.int g.int,h.zero,g.zero,add_zero]
  · exact ((h.fourth.add g.fourth).const_mul 8).mono_nonneg
      (((h.meas.add g.meas).pow_const _).aestronglyMeasurable)
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ => fourth_add _ _)

omit [IsProbabilityMeasure P] in
theorem scale (h : Centered P X) (c : ℝ) : Centered P (fun ω => c * X ω) := by
  refine ⟨h.meas.const_mul c,?_,?_⟩
  · rw [integral_const_mul,h.zero,mul_zero]
  · simp_rw [mul_pow]
    exact h.fourth.const_mul _

theorem q_add (h : Centered P X) (g : Centered P Y) :
    q P (fun ω => X ω + Y ω) ≤ 8 * (q P X + q P Y) := by
  rw [q,q,q,← integral_add h.fourth g.fourth,← integral_const_mul]
  exact integral_mono (h.add g).fourth ((h.fourth.add g.fourth).const_mul 8)
    (fun _ => fourth_add _ _)

theorem zero_var (P : Measure Ω) [IsProbabilityMeasure P] :
    Centered P (fun _ => 0) :=
  ⟨measurable_const,by simp,integrable_const _⟩

theorem sum (S : Finset ι) (h : ∀ i ∈ S, Centered P (Z i)) :
    Centered P (fun ω => ∑ i ∈ S, Z i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero_var P
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem q_sum (S : Finset ι) (h : ∀ i ∈ S, Centered P (Z i)) :
    q P (fun ω => ∑ i ∈ S, Z i ω) ≤ 8 ^ S.card * ∑ i ∈ S, q P (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [q]
  | @insert i S hi ih =>
    have h' : ∀ j ∈ S, Centered P (Z j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine ((h i (Finset.mem_insert_self ..)).q_add (sum S h')).trans ?_
    rw [mul_add (8^S.card)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (le_mul_of_one_le_left (q_nn _ _) (one_le_pow₀ (by norm_num))) (ih h')) (by norm_num)

end Centered

omit [IsProbabilityMeasure P] in
theorem v_scale (P : Measure Ω) (X : Ω → ℝ) (c : ℝ) :
    v P (fun ω => c * X ω) = c^2 * v P X := by
  simp only [v,mul_pow,integral_const_mul]

omit [IsProbabilityMeasure P] in
theorem q_scale (P : Measure Ω) (X : Ω → ℝ) (c : ℝ) :
    q P (fun ω => c * X ω) = c^4 * q P X := by
  simp only [q,mul_pow,integral_const_mul]

end NonlinearEW.Positive.Normal
