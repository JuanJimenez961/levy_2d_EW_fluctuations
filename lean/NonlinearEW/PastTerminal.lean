import NonlinearEW.PastBound
import NonlinearEW.PAMConcentration

/-! First moments of the centered and normalized terminal observation,
and its approximation along the canonical decreasing cutoffs. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
open NonlinearEW.White NonlinearEW.Hilbert.Input
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω (Jump 2)} [IsSFiniteKernel N] {α β a s t : ℝ}

variable (D : Flat.Probe)
variable (hN : SatisfiesMecke N P (intensity 2 α))
  (hα : 1 < α) (h₂ : α < 2) (hβ : 0 < β)

omit [IsSFiniteKernel N] in
lemma value_cut (N : Kernel Ω (Jump 2)) (α β : ℝ) (k : ℕ) (ω : Ω) :
    value D α β (invLevel k) (N ω) = D.data.observationCut N α β k ω / fluctScale α β := by
  unfold value Data.observationCut
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ = D.h x * (D.data.uCut N α β k (D.t,x) ω - evolve (fun _ => 1) D.t x)
  rw [D.cut_field N α β k (D.t,x) D.ht,Flat.heat_one D.ht]
  rfl

include hN hα h₂ hβ in
lemma value_l1 :
    Tendsto (fun k => ∫⁻ ω, ‖value D α β (invLevel k) (N ω) - D.fluctuation N α β ω‖ₑ ∂P)
      atTop (𝓝 0) := by
  have hh := ENNReal.Tendsto.const_mul (D.data.observation_l1 hN hα h₂ hβ.le)
    (a:=‖(fluctScale α β)⁻¹‖ₑ) (Or.inr eNorm_ne_top)
  rw [mul_zero] at hh
  apply hh.congr
  intro k
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [value_cut,← D.normalization]
  change _ = ‖_ / fluctScale α β - D.data.observation N α β ω / fluctScale α β‖ₑ
  rw [← sub_div,div_eq_inv_mul,eNorm_mul]

include hN hα hβ in
lemma value_int (ha : 0 < a) : Integrable (fun ω => value D α β a (N ω)) P :=
  ((ready D hN hα hβ.le ha).current_int hN D.t).congr (terminal D hN hα hβ.le ha)

include hN hα h₂ hβ in
lemma fluct_int : Integrable (D.fluctuation N α β) P := by
  rw [← D.normalization]
  exact (D.data.observation_int hN hα h₂ hβ.le).div_const _

include hN hα h₂ hβ in
lemma terminal_abs_limit :
    Tendsto (fun k => ∫ ω, |value D α β (invLevel k) (N ω)| ∂P) atTop
      (𝓝 (∫ ω, |D.fluctuation N α β ω| ∂P)) := by
  have hh := value_l1 D hN hα h₂ hβ
  have hg := fluct_int D hN hα h₂ hβ
  have hf (k) := value_int D hN hα hβ (invLevel_pos k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh' := (ENNReal.tendsto_toReal (a:=0) ENNReal.zero_ne_top).comp hh
  rw [ENNReal.toReal_zero] at hh'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hh'
  change _ ≤ (∫⁻ ω, ‖value D α β (invLevel k) (N ω) - D.fluctuation N α β ω‖ₑ ∂P).toReal
  have hi : Integrable (fun ω => value D α β (invLevel k) (N ω) - D.fluctuation N α β ω) P :=
    (hf k).sub hg
  rw [← integral_sub (hf k).abs hg.abs,← integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((hf k).abs.sub hg.abs).norm) hi.norm (fun ω => ?_))
  simpa only [Real.norm_eq_abs] using abs_abs_sub_abs_le (value D α β (invLevel k) (N ω)) (D.fluctuation N α β ω)

end NonlinearEW.Compensator
