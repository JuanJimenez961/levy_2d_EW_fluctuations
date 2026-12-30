import NonlinearEW.L1Pass

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal Topology
noncomputable section
namespace NonlinearEW
namespace White

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Space 2))} [IsSFiniteKernel N] {α β a p T : ℝ}

namespace Data
variable (D : Data)


theorem observationCut_meas (k : ℕ) : Measurable (D.observationCut N α β k) :=
  (D.cut_meas (N:=N) (α:=α) (β:=β) k).stronglyMeasurable.integral_prod_left'.measurable

/-- A quantitative comparison on the original probability space.
Both the small and the large marks of the PAM are present. -/
theorem compare (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0<β) (hp : α<p) (hp2 : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    {X : Ω → ℝ} (hX : IsIntegral D.o.asTest α N P X) :
    eLpNorm (D.observation N α β - fluctScale α β • X) 1 P ≤
      (∫⁻ x, ‖D.o.test x‖ₑ) * ENNReal.ofReal (D.errorCost α β p) := by
  have hu := eLpNorm_L1_limit D.observation_meas (fun k => D.observationCut_meas k)
    (D.observation_l1 hN hα (hp.trans hp2) hβ.le)
  refine pass hu (Y':=fun k => signedCut D.o.asTest α N (invLevel k))
    (hX.approx.comp inverse_levels) (fun k => ?_)
  have hm := (D.observationCut_meas (N:=N) (α:=α) (β:=β) k).sub
    ((measurable_signedCut (N:=N) D.o.asTest α (invLevel k)).const_smul (fluctScale α β))
  rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
  exact D.cut_error hN hα hβ hp hp2 hc k


def normalized (N : Kernel Ω Profile.Z) (α β : ℝ) (ω : Ω) :=
  D.observation N α β ω / fluctScale α β

theorem normalized_meas : Measurable (D.normalized N α β) :=
  D.observation_meas.div_const _

theorem normalized_int (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (h₂ : α<2) (hβ : 0≤β) : Integrable (D.normalized N α β) P :=
  (D.observation_int hN hα h₂ hβ).div_const _


theorem normalized_error (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1<α)
    (hβ : 0<β) (hp : α<p) (hp2 : p<2) (hc : cost α β p D.o.time ≤ 1/4)
    {X : Ω → ℝ} (hX : IsIntegral D.o.asTest α N P X) :
    ∫ ω, |D.normalized N α β ω - X ω| ∂P ≤
      (∫ x, |D.o.test x|) * (D.errorCost α β p / fluctScale α β) := by
  let A := fluctScale α β
  let F := D.observation N α β - A • X
  have hA : 0 < A := fluctScale_pos hα (hp.trans hp2) hβ
  have hf : Measurable F := D.observation_meas.sub (hX.meas.const_smul A)
  have hn : 0 ≤ D.errorCost α β p := (mul_nonneg D.f.nn (add_nonneg
    (amount_nn D.m hα hβ.le hp hp2 D.o.pos.le)
    (amount_nn D.n hα hβ.le hp hp2 D.o.pos.le)))
  have hr := D.compare hN hα hβ hp hp2 hc hX
  change eLpNorm F 1 P ≤ _ at hr
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at hr
  have hraw := ENNReal.toReal_mono (ENNReal.mul_ne_top D.o.testInt.2.ne
    ENNReal.ofReal_ne_top) hr
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hn] at hraw
  have he (ω : Ω) : |D.normalized N α β ω - X ω| = |F ω| / A := by
    have h : D.normalized N α β ω - X ω = F ω / A := by
      dsimp only [normalized,F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [sub_div, mul_div_cancel_left₀ _ hA.ne']
    rw [h,abs_div,abs_of_pos hA]
  simp_rw [he]
  rw [integral_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hA.le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => abs_nonneg (F ω)))
    hf.norm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun x => abs_nonneg (D.o.test x))) D.o.testInt.abs.aestronglyMeasurable]
  simp only [Real.eNorm_eq_ofReal_abs] at hraw
  exact hraw

end Data
end White
end NonlinearEW
