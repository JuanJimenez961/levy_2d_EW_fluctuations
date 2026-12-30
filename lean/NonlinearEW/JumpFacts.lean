import NonlinearEW.JumpPrimitive

/-! Values at an atom and at almost every deterministic integration time. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}

structure Admissible (N : Kernel Ω (Jump d)) (P : Measure Ω) (α : ℝ) (j : Input d) : Prop where
  meas : Measurable (uncurry j)
  past : IsPredictableFun j
  start : ∀ z m, z.1 ≤ 0 → j z m = 0
  finite : (∫⁻ ω, ∫⁻ z, ‖j z (N ω)‖ₑ ∂intensity d α ∂P) ≠ ∞

namespace Admissible
variable (hj : Admissible N P α j) (hN : SatisfiesMecke N P (intensity d α))

include hj hN in
theorem paths :
    ∀ᵐ ω ∂P, Integrable (fun z => j z (N ω)) (N ω) ∧
      Integrable (fun z => j z (N ω)) (intensity d α) :=
  ae_integrable_of_mecke (meckeOn_of_satisfiesMecke hN univ) hj.meas (by simp) hj.past hj.finite

include hj in
omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem before_zero (m : Env d) : before α j 0 m = 0 := by
  have h (μ : Env d) : timePrelimit Prod.fst μ (fun z => j z m) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => hj.start z m ?_
    exact (show z.1 < 0 from hz).le
  rw [before,h,h,sub_self]

include hj in
omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem current_zero (m : Env d) : current α j 0 m = 0 := by
  have h (μ : Env d) : timePrimitive Prod.fst μ (fun z => j z m) 0 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => hj.start z m hz
  rw [current,h,h,sub_self]

include hj hN in
theorem noise_time :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂N ω, current α j z.1 (N ω) - before α j z.1 (N ω) = j z (N ω) := by
  filter_upwards [hj.paths hN,ae_finitize_eq hN,ae_noise_restrict_own_time hN] with ω hi hf hm
  filter_upwards [hm] with z hz
  rw [increment _ _ _ hf hi.1 hi.2, hz, integral_dirac]

include hj hN in
theorem fixed_time (s : ℝ) :
    ∀ᵐ ω ∂P, current α j s (N ω) = before α j s (N ω) := by
  filter_upwards [hj.paths hN,ae_finitize_eq hN,ae_noise_time_slice_zero hN s] with ω hi hf hz
  rw [← sub_eq_zero,increment _ _ _ hf hi.1 hi.2,Measure.restrict_eq_zero.mpr hz,
    integral_zero_measure]

attribute [local irreducible] current before

include hj hN in
theorem intensity_time :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂intensity d α, current α j z.1 (N ω) = before α j z.1 (N ω) := by
  have hu : Measurable (fun u : Ω × Jump d => (u.2.1,N u.1)) :=
    measurable_snd.fst.prodMk (N.measurable.comp measurable_fst)
  rw [Measure.ae_ae_comm (p:=fun (ω : Ω) (z : Jump d) => current α j z.1 (N ω) = before α j z.1 (N ω)) (measurableSet_eq_fun
    ((current_meas α hj.meas).comp hu) ((before_meas α hj.meas).comp hu))]
  exact ae_of_all _ fun z => hj.fixed_time hN z.1

include hj in
omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem intensity_integrable :
    Integrable (fun u : Ω × Jump d => j u.2 (N u.1)) (P.prod (intensity d α)) := by
  have hm : Measurable (fun u : Ω × Jump d => j u.2 (N u.1)) := (measurable_comp_kernel (N:=N) hj.meas).comp measurable_swap
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,lintegral_prod _ hm.eNorm.aemeasurable]
  exact hj.finite.lt_top

include hj hN in
theorem comp_integrable :
    Integrable (fun ω => compInt j (intensity d α) (N ω)) P := by
  have hm := (measurable_compInt_kernel (μ:=intensity d α) N hj.meas).aestronglyMeasurable (μ:=P)
  refine ⟨hm,?_⟩
  exact (lintegral_compInt_le (meckeOn_of_satisfiesMecke hN univ)
    hj.meas (by simp) hj.past).trans_lt
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hj.finite).lt_top

include hj hN in
theorem comp_zero : (∫ ω, compInt j (intensity d α) (N ω) ∂P) = 0 :=
  integral_compInt_eq_zero (meckeOn_of_satisfiesMecke hN univ) hj.meas (by simp) hj.past hj.finite

include hj in
omit [IsProbabilityMeasure P] [IsSFiniteKernel N] in
theorem transform {f : ℝ → ℝ → ℝ → ℝ}
    (hm : Measurable fun u : ℝ × ℝ × ℝ => f u.1 u.2.1 u.2.2)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ s x z, ‖f s x z‖ ≤ C * ‖z‖)
    (hs : ∀ s x z, s ≤ 0 → f s x z = 0) :
    Admissible N P α (fun z m => f z.1 (before α j z.1 m) (j z m)) := by
  refine ⟨hm.comp (measurable_fst.fst.prodMk
    (((before_meas α hj.meas).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk hj.meas)),
    ?_,fun _ _ h => hs _ _ _ h,?_⟩
  · intro z x m hz
    dsimp only
    rw [before_dirac α hj.past x z.1 m hz, hj.past z x m hz]
  · apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=C)) hj.finite)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    have h := ENNReal.ofReal_le_ofReal (hb z.1 (before α j z.1 (N ω)) (j z (N ω)))
    rw [ENNReal.ofReal_mul hc, ofReal_norm,ofReal_norm] at h
    exact h

end Admissible
end NonlinearEW.Compensator
