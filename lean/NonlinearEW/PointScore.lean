import NonlinearEW.PointInput
import NonlinearEW.ThinMonotone

/-! A comparison valid at each cutoff. The bounded concave function
`deficit (v-1)` controls the score of a nonnegative terminal value `v`. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable {x : Space 2} {R H η δ : ℝ}

open Root
attribute [local irreducible] current before

def deficit (v : ℝ) := f (-1) + 1 + v - f v

lemma deficit_le (v : ℝ) : deficit v ≤ 3 := by
  have h : f (-1) ≤ 2 := by have hh := upper (-1); norm_num at hh; exact hh
  unfold deficit
  linarith [le_abs_self v,lower v]

lemma deficit_le_linear {v : ℝ} (hv : 0 ≤ 1+v) : deficit v ≤ 2*(1+v) := by
  have h := test.lipschitz (-1) (1+v)
  change ‖f (-1+(1+v)) - f (-1)‖ ≤ 1 * ‖1+v‖ at h
  rw [show -1+(1+v) = v by ring,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv] at h
  unfold deficit
  linarith [neg_le_abs (f v-f (-1))]

lemma min_le_deficit {u : ℝ} (hu : 0 ≤ u) : min u 1 ≤ deficit (u-1) := by
  unfold deficit
  rcases le_total u 1 with h|h
  · rw [min_eq_left h]
    have hf : f (u-1) ≤ f (-1) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    linarith
  rw [min_eq_right h]
  have h' := upper (u-1)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at h'
  have hl := lower (-1)
  rw [abs_neg,abs_one] at hl
  linarith

section
variable {j : Input 2} (hj : Admissible N P α j) (hN : SatisfiesMecke N P (intensity 2 α))
include hj hN

theorem mean_zero (t : ℝ) :
    (∫ ω, current α j t (N ω) ∂P) = 0 := by
  have h := hj.stop t
  rw [integral_congr_ae (current_eq hN j t)]
  exact integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) h.meas
    (by simp) h.past h.finite

theorem deficit_identity (ht : 0 < t) :
    Integrable (fun ω => deficit (current α j t (N ω))) P ∧
      (∫ ω, deficit (current α j t (N ω)) ∂P) =
        f (-1) - ∫ u, weight α t N j u ∂P.prod (intensity 2 α) := by
  have hi := (test.identity hj hN ht).1
  change Integrable (fun ω => f (current α j t (N ω)) - f 0) P at hi
  rw [zero] at hi
  have hh := hj.current_int hN t
  have he (x : ℝ) : deficit x = f (-1) + x - (f x - 1) := by unfold deficit; ring
  simp_rw [he]
  refine ⟨((integrable_const _).add hh).sub hi,?_⟩
  have hl : Integrable (fun ω => f (-1) + current α j t (N ω)) P :=
    (integrable_const _).add hh
  rw [integral_sub hl hi,integral_add (integrable_const _) hh,
    integral_const,probReal_univ,one_smul,mean_zero hj hN,add_zero,identity hj hN ht]

theorem earlier_dominates (hs : 0 < s) (hst : s ≤ t) :
    (∫ ω, deficit (current α j t (N ω)) ∂P) ≤ ∫ ω, deficit (before α j s (N ω)) ∂P := by
  have he := (hj.fixed_time hN s).mono fun ω h => congrArg deficit h
  rw [← integral_congr_ae he,(deficit_identity hj hN hs).2,
    (deficit_identity hj hN (hs.trans_le hst)).2]
  exact sub_le_sub_left (integral_mono (test.gain_integrable hj s)
    (test.gain_integrable hj t) (weight_mono hst)) _

end

end Point
end NonlinearEW.Compensator
