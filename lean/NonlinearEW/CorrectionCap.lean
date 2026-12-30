import NonlinearEW.CorrectionSecond
import NonlinearEW.CorrectionTailLimit

/-! Mixed expectations after removing the lower cutoff. The upper bound on the rescaled marks is fixed. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Correction
open NonlinearEW.White NonlinearEW.White.Profile NonlinearEW.Sharp.Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Z} [IsSFiniteKernel N] {α β a b p C M δ : ℝ}
  {L : Z → Z → ℝ} {f : Z → ℝ} {F : ℝ → ℝ} (D : Flat.Probe)

abbrev capLinear (P : Measure Ω) (N : Kernel Ω Z) (α M : ℝ) :=
  linear D P N α (ceiling α M)
abbrev capSecond (P : Measure Ω) (N : Kernel Ω Z) (α β M : ℝ) :=
  second D P N α β (ceiling α M) (gap α)

def mixOne (P : Measure Ω) (N : Kernel Ω Z) (α β M : ℝ) (F : ℝ → ℝ) :=
  ∫ ω, capSecond D P N α β M ω * F (capLinear D P N α M ω) ∂P
def mixTwo (P : Measure Ω) (N : Kernel Ω Z) (α β M : ℝ) (F : ℝ → ℝ) :=
  ∫ ω, (capSecond D P N α β M ω)^2 * F (capLinear D P N α M ω) ∂P

variable (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 1 < α)
  (h₂ : α < 2) (hβ : 0 < β) (hM : 1 ≤ M) (hmax : ceiling α M ≤ cutHeight β)
  {d e k : ℝ → ℝ}

lemma ceiling_pos (hα : 1 < α) (h₂ : α < 2) (hM : 1 ≤ M) :
    0 < ceiling α M := mul_pos (zero_lt_one.trans_le hM) (cutoff_pos hα h₂)

include hN hα h₂ hβ hM hmax

theorem mixed_cap (h : Smooth F d e C) (h' : Smooth d e k C) (hc : ∀ x, |F x| ≤ 1) :
    |mixOne D P N α β M d| ≤ firstBudget D M C α β (∫ ω, k (capLinear D P N α M ω) ∂P) ∧
    |mixTwo D P N α β M F - (∫ ω, F (capLinear D P N α M ω) ∂P) * keptMass D α β M| ≤
      secondBudget D M C α β := by
  have hb := ceiling_pos hα h₂ hM
  have hd := gap_pos h₂
  have hd' := (gap_bound hα h₂).1
  let b := ceiling α M
  have hY := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (observed_limit D hN hα h₂ hβ hb)
  obtain ⟨r,A,hr,H⟩ := common hY (linear_spec D hN hα h₂ hb)
    (second_spec D hN hα h₂ hβ hM le_rfl hd hd' hmax hb)
  have hj (n : ℕ) : Measurable ((linearSequence D N α b ∘ r) n) := J_meas D α _ _
  have hs (n : ℕ) : Measurable ((secondSequence D N α β b (gap α) ∘ r) n) :=
    double_meas α (kept_meas D ..)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  have hD : Continuous d := continuous_iff_continuousAt.mpr fun x => (h.second x).continuousAt
  have hk : Continuous k := (LipschitzWith.of_dist_le_mul (K:=⟨C,h'.nn⟩) (fun x y =>
    by simp only [Real.dist_eq];exact h'.lip x y)).continuous
  have hm₁ := H.mixed hj hs (g:=id) continuous_id (fun x => by
    change |x| ≤ _
    nlinarith [sq_nonneg (1 - |x|),sq_abs x]) hD h.bd
  have hm₂ := H.mixed hj hs (g:=fun x => x^2) (by fun_prop)
    (fun x => by rw [abs_of_nonneg (sq_nonneg x)]; linarith) hF hc
  have hk' := bounded_conv hj H.lin hk h'.be
  have hf' := bounded_conv hj H.lin hF hc
  have hm := (keptMass_band_limit D hα h₂ hβ hM).comp hr
  constructor
  · have ht : Continuous (firstBudget D M C α β) := by unfold firstBudget; fun_prop
    exact le_of_tendsto_of_tendsto' hm₁.abs (ht.continuousAt.tendsto.comp hk') fun n =>
      first_estimate D hN hα h₂ hβ (Cutoff.level_pos hb (r n)) (Cutoff.level_le hb.le _)
        hM le_rfl h' h.bd (gap α)
  · exact le_of_tendsto' (hm₂.sub (hf'.mul hm)).abs fun n =>
      second_estimate D hN hα h₂ hβ (Cutoff.level_pos hb (r n)) (Cutoff.level_le hb.le _)
        hM hmax h hc

end NonlinearEW.Sharp.Correction
