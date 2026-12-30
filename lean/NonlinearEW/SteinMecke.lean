import NonlinearEW.SteinFactors
import NonlinearEW.LinearTest

open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW
namespace Stein

variable {v : ℝ≥0} {x y : ℝ} {f : ℝ → ℝ}

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω (Atom (Fin d → ℝ))} [IsSFiniteKernel N] {μ : Measure (Atom (Fin d → ℝ))}
  [SigmaFinite μ] {q : Atom (Fin d → ℝ) → ℝ} {Y : Ω → ℝ} {C α l : ℝ}


theorem bounded_int {F : ℝ → ℝ} (hm : Measurable Y) (hF : Measurable F)
    (hb : ∀ x, |F x| ≤ C) : Integrable (fun ω => F (Y ω)) P :=
  (integrable_const C).mono' (hF.comp hm).aestronglyMeasurable
    (ae_of_all _ fun ω => hb (Y ω))

theorem mecke (hN : SatisfiesMecke N P μ)
    (hm : Measurable q) (hi : Integrable q μ) (hY : Measurable Y) (iY : Integrable Y P)
    (hrep : ∀ᵐ ω ∂P, Y ω = (∫ z, q z ∂N ω) - ∫ z, q z ∂μ)
    {F : ℝ → ℝ} (hF : Measurable F) (hb : ∀ x, |F x| ≤ C) :
    (∫ ω, Y ω * F (Y ω) ∂P) =
      ∫ z, (∫ ω, q z * (F (Y ω+q z)-F (Y ω)) ∂P) ∂μ := by
  let A := Atom (Fin d → ℝ)
  let X (m : Measure A) := compInt (fun z _ => q z) μ m
  let G (z : A) (m : Measure A) := q z * F (X m)
  have hq : Measurable (uncurry fun (z : A) (_ : Measure A) => q z) := hm.comp measurable_fst
  have h₁ : Measurable (fun u : A × Ω => G u.1 (N u.2)) :=
    (hm.comp measurable_fst).mul
      (hF.comp ((measurable_compInt_kernel (μ:=μ) N hq).comp measurable_snd))
  have h₂ : Measurable (fun u : A × Ω => G u.1 (N u.2+Measure.dirac u.1)) := by
    let M := N.comap (@Prod.snd A Ω) measurable_snd +
      Kernel.deterministic (@Prod.fst A Ω) measurable_fst
    have hk (u : A × Ω) : M u = N u.2 + Measure.dirac u.1 := by
      rw [show M = _ from rfl, add_apply,Kernel.comap_apply,Kernel.deterministic_apply]
    have hx := measurable_compInt_kernel (μ:=μ) M hq
    simp only [hk] at hx
    exact (hm.comp measurable_fst).mul (hF.comp hx)
  have hint : (∫⁻ ω, ∫⁻ z, ‖G z (N ω)‖ₑ ∂N ω ∂P) ≠ ∞ := by
    rw [hN.mecke (fun z m => ‖G z m‖ₑ) h₁.eNorm h₂.eNorm]
    apply ne_of_lt
    have hf : ∫⁻ z, ‖q z‖ₑ * ENNReal.ofReal C ∂μ < ∞ := by
      rw [lintegral_mul_const _ hm.eNorm]
      exact ENNReal.mul_lt_top hi.2 ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hf
    refine le_trans (lintegral_mono (g:=fun _ => ‖q z‖ₑ * ENNReal.ofReal C) fun ω => ?_) ?_
    · unfold G
      rw [eNorm_mul,Real.eNorm_eq_ofReal_abs (F _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hb _))
    simp
  have he := integral_integral_mecke (F:=G) (meckeOn_of_satisfiesMecke hN univ)
    h₁ h₂ (fun z _ hz => absurd (mem_univ z) hz) hint
  have hrep' : ∀ᵐ ω ∂P, Y ω = X (N ω) := hrep
  have he' : (∫ ω, Y ω * F (Y ω) + (∫ z, q z ∂μ) * F (Y ω) ∂P) =
      ∫ z, (∫ ω, q z * F (Y ω+q z) ∂P) ∂μ := by
    refine Eq.trans (integral_congr_ae ?_) (he.trans ?_)
    · filter_upwards [hrep,hrep'] with ω hw hw'
      change Y ω * F (Y ω) + _ = ∫ z, q z * F (X (N ω)) ∂N ω
      rw [integral_mul_const,← hw',← add_mul,hw,sub_add_cancel]
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae ?_)
    filter_upwards [hrep,ae_integrable_deterministic hN hm hi] with ω hw hiω
    change q z * F (X (N ω+Measure.dirac z)) = q z * F (Y ω+q z)
    congr 2
    unfold X compInt
    rw [integral_add_measure hiω (integrable_dirac (by finiteness)),integral_dirac,hw]
    ring
  have hf := bounded_int (P:=P) hY hF hb
  have hfun : Measurable (fun p : A × Ω => q p.1 * F (Y p.2+q p.1)) := by fun_prop
  have hpair : Integrable (fun p : A × Ω => q p.1 * F (Y p.2+q p.1)) (μ.prod P) :=
    (hi.abs.mul_prod (integrable_const C)).mono' hfun.aestronglyMeasurable
      (ae_of_all _ fun p => by
        simp only [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
  have heq (z : A) : (∫ ω, q z * (F (Y ω+q z)-F (Y ω)) ∂P) =
      (∫ ω, q z * F (Y ω+q z) ∂P) - q z * (∫ ω, F (Y ω) ∂P) := by
    simp_rw [mul_sub]
    rw [integral_sub ((bounded_int (P:=P) (hY.add_const (q z)) hF hb).const_mul _) (hf.const_mul _),
      integral_const_mul (q z) (fun ω => F (Y ω))]
  simp_rw [heq]
  rw [integral_sub hpair.integral_prod_left (hi.mul_const _),← he',integral_mul_const,
    integral_add (iY.mul_bdd (g:=fun ω => F (Y ω)) (hF.comp hY).aestronglyMeasurable
      (ae_of_all P fun ω => show ‖F (Y ω)‖ ≤ C from hb _)) (hf.const_mul _),
    integral_const_mul (∫ z, q z ∂μ) (fun ω => F (Y ω)),add_sub_cancel_right]
end Stein
end NonlinearEW
