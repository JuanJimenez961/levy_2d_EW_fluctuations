import NonlinearEW.JumpCurvature

/-! A first-moment bound on the past and a localized energy estimate.
All constants are independent of the lower mark cutoff. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}
variable (hj : Admissible N P α j) (hN : SatisfiesMecke N P (intensity d α))

def stopAt (t : ℝ) (j : Input d) : Input d :=
  fun z m => if z.1 ≤ t then j z m else 0

include hj in
omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
lemma Admissible.stop (t : ℝ) : Admissible N P α (stopAt t j) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) hj.meas
    measurable_const, ?_,?_,ne_top_of_le_ne_top hj.finite ?_⟩
  · intro z x m h
    simp only [stopAt,hj.past z x m h]
  · intro z m h
    simp [stopAt,hj.start z m h]
  · refine lintegral_mono fun ω => lintegral_mono fun z => ?_
    simp only [stopAt]
    split <;> simp

include hN in
omit [IsSFiniteKernel N] in
theorem current_eq (j : Input d) (s : ℝ) :
    (fun ω => current α j s (N ω)) =ᵐ[P]
      fun ω => compInt (stopAt s j) (intensity d α) (N ω) := by
  filter_upwards [ae_finitize_eq hN] with ω hf
  simp only [current,compInt,timePrimitive,hf,← integral_indicator (measurable_fst measurableSet_Iic),
    indicator,mem_preimage,mem_Iic,stopAt]

include hj hN in
theorem Admissible.current_int (s : ℝ) : Integrable (fun ω => current α j s (N ω)) P :=
  ((hj.stop s).comp_integrable hN).congr (current_eq hN j s).symm

namespace Root
attribute [local irreducible] current before
def weight (α t : ℝ) (N : Kernel Ω (Jump d)) (j : Input d) (u : Ω × Jump d) :=
  test.gain α t j u.2 (N u.1)

omit [IsSFiniteKernel N] in
theorem weight_nn : 0 ≤ weight α t N j := by
  intro u
  simp only [weight,Smooth.gain_eq,Pi.zero_apply]
  split
  · exact nonneg _ _
  exact le_rfl

omit [IsSFiniteKernel N] in
theorem weight_mono (h : t ≤ T) : weight α t N j ≤ weight α T N j := by
  intro u
  simp only [weight,Smooth.gain_eq]
  by_cases hu : u.2.1 ∈ Ioc 0 t
  · simp only [ite_eq_left hu,ite_eq_left (Ioc_subset_Ioc_right h hu),le_refl]
  rw [ite_eq_right hu]
  exact weight_nn (α:=α) (t:=T) (N:=N) (j:=j) u |>.trans_eq (test.gain_eq _ _ _ _ _)

include hj hN in
lemma identity (ht : 0 < t) :
    (∫ ω, f (current α j t (N ω))-1 ∂P) =
      ∫ u, weight α t N j u ∂P.prod (intensity d α) := by
  unfold weight
  rw [integral_prod _ (test.gain_integrable hj t)]
  have h := (test.identity hj hN ht).2
  change (∫ ω, f (current α j t (N ω)) - f 0 ∂P) = _ at h
  rw [zero] at h
  exact h

include hj hN in
lemma weight_le (ht : 0 < t) :
    (∫ u, weight α t N j u ∂P.prod (intensity d α)) ≤ ∫ ω, |current α j t (N ω)| ∂P := by
  rw [← identity hj hN ht]
  have h := (test.identity hj hN ht).1
  change Integrable (fun ω => f (current α j t (N ω)) - f 0) P at h
  rw [zero] at h
  refine integral_mono h (hj.current_int hN t).abs ?_
  intro ω
  exact sub_le_iff_le_add'.mpr (upper _)

include hj hN in
theorem past_le (ht : 0 < t) (htT : t ≤ T) :
    (∫ ω, |before α j t (N ω)| ∂P) ≤ 1 + ∫ ω, |current α j T (N ω)| ∂P := by
  have h := (test.identity hj hN ht).1
  change Integrable (fun ω => f (current α j t (N ω)) - f 0) P at h
  rw [zero] at h
  have h₁ := integral_mono (test.gain_integrable hj t) (test.gain_integrable hj T)
    (weight_mono htT)
  have hc : (fun ω => |before α j t (N ω)|) =ᵐ[P] fun ω => |current α j t (N ω)| := by
    filter_upwards [hj.fixed_time hN t] with ω hω using congrArg abs hω.symm
  have he := integral_sub (hj.current_int hN t).abs (integrable_const (1:ℝ))
  simp only [integral_const,probReal_univ,one_smul] at he
  rw [integral_congr_ae hc,← sub_le_iff_le_add',← he]
  refine le_trans ?_ (le_trans (identity hj hN ht).le (h₁.trans (weight_le hj hN (ht.trans_le htT))))
  exact integral_mono ((hj.current_int hN t).abs.sub (integrable_const _)) h fun ω =>
    sub_le_sub (lower _) le_rfl

end Root
end NonlinearEW.Compensator
