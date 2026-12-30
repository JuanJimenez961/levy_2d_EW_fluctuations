import NonlinearEW.BiasVariance
import NonlinearEW.BiasGaussian

/-! Cubic error on normalized jumps no larger than two. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Bias
open NonlinearEW.White NonlinearEW.White.Profile


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a b p C M : ℝ}
  (D : Flat.Probe)

def thirdCost := D.bound^2 * (4 * phiMass D)
lemma thirdCost_nn : 0 ≤ thirdCost D := by
  unfold thirdCost
  positivity [phiMass_nn D]

theorem q_cubic (hα : 1 < α) (h₂ : α < 2) (ha : 0 ≤ a) :
    Integrable (fun z => |q D α a (2 * Stein.cutoff α) z|^3) (intensity 2 α) ∧
      (∫ z, |q D α a (2 * Stein.cutoff α) z|^3 ∂intensity 2 α) ≤ thirdCost D * (2-α) := by
  let c := 2 * Stein.cutoff α
  have h := q_mark D hα h₂ ha (by norm_num : (0:ℝ) ≤ 2) (le_refl c)
    (by norm_num : (0:ℝ) < 2) (by linarith)
  simp_rw [Real.rpow_two] at h
  have hb (z : Z) : |q D α a c z| ^ 3 ≤
      D.bound^2 * (|q D α a c z| * mark α a c z.2.2 ^ 2) := by
    have hl := pow_le_pow_left₀ (abs_nonneg _) (q_bound D hα h₂ ha c z) 2
    simpa only [mul_pow, ←pow_succ', mul_left_comm |q D α a c z|] using
      mul_le_mul_of_nonneg_left hl (abs_nonneg (q D α a c z))
  have hi := h.1.const_mul (D.bound^2)
  have hi' : Integrable (fun z => |q D α a c z| ^ 3) (intensity 2 α) :=
    hi.mono' (((continuous_abs.measurable.comp (q_meas D α a c)).pow_const 3).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)];exact hb z)
  refine ⟨hi', (integral_mono hi' hi hb).trans ?_⟩
  rw [integral_const_mul,thirdCost,mul_assoc (D.bound^2)]
  refine mul_le_mul_of_nonneg_left (h.2.trans ?_) (sq_nonneg _)
  have hm : (2:ℝ)^(2+1-α) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : 2+1-α ≤ 2)).trans_eq (by norm_num [Real.rpow_two])
  have hd := div_le_self (sub_pos.mpr h₂).le (show 1 ≤ 2+1-α by linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hd hm (by positivity) (sub_pos.mpr h₂).le)
    (phiMass_nn D)).trans_eq (by ring)

lemma subband (h : b ≤ C) (z : Z) :
    q D α a b z = 0 ∨ q D α a b z = q D α a C z := by
  by_cases hz : z.2.2 ∈ Ioc a b
  · right
    simp only [q,Stein.product,mark,indicator_of_mem hz,indicator_of_mem (Ioc_subset_Ioc_right h hz)]
  · left
    simp [q,Stein.product,mark,hz]

lemma term_inequality {u : ℝ} (hu : 0 < u) (h : b ≤ C) (x : ℝ) (z : Z) :
    q D α a b z^2*dF u x - u^2*|q D α a b z|^3 ≤
      q D α a C z * (F u (x+q D α a C z) - F u x) := by
  rcases subband D (α:=α) (a:=a) h z with hz|hz
  · simpa [hz] using (product_pos hu x (q D α a C z))
  rw [hz]
  exact product_lower _ _ _

end NonlinearEW.Sharp.Bias
