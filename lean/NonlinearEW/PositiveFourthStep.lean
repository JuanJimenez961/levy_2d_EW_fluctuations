import NonlinearEW.PositiveFrame

/-!
# Splitting off the latest visit in a stochastic fourth moment
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Positive
namespace Moment
open NonlinearEW.Ordered (Domain simplex I)
open NonlinearEW.Compensator
open StablePAM.SectionFour

variable {A : Type} [MeasurableSpace A] {ν : Measure A} [SigmaFinite ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α : ℝ}
    {k : ℕ} {T : A → ℝ} {F : A → Ordered.Path (Fin d → ℝ) → ℝ}

def outer (α : ℝ) (k : ℕ) (T : A → ℝ)
    (F : A → Ordered.Path (Fin d → ℝ) → ℝ) (a : A) : Input d :=
  Ordered.step (intensity d α) k (T a) (F a)

theorem outer_joint (α : ℝ) (k : ℕ) (ht : Measurable T) (hf : Measurable (uncurry F)) :
    Joint (outer α k T F) := by
  let g : A × Jump d × Env d → Ordered.Path (Fin d → ℝ) → ℝ :=
    fun v => cut T F (v.1,v.2.1)
  have hg : Measurable (uncurry g) := (cut_meas ht hf).comp
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)
  unfold Joint outer
  simp_rw [step_cut]
  exact Ordered.measurable_I_param k measurable_snd.fst.fst hg measurable_snd.snd

def fourthMoment (N : Kernel Ω (Jump d)) (P : Measure Ω) (α : ℝ)
    (ν : Measure A) (k : ℕ) (T : A → ℝ)
    (F : A → Ordered.Path (Fin d → ℝ) → ℝ) :=
  ∫⁻ ω, (∫⁻ a, ‖I (intensity d α) k (T a) (F a) (N ω)‖ₑ ^ 2 ∂ν)^2 ∂P

attribute [local irreducible] compInt I

omit [IsSFiniteKernel N] [SigmaFinite ν] in
theorem fourthMoment_succ (hN : SatisfiesMecke N P (intensity d α)) (k : ℕ)
    (T : A → ℝ) (F : A → Ordered.Path (Fin d → ℝ) → ℝ) :
    fourthMoment N P α ν (k+1) T F =
      ∫⁻ ω, (∫⁻ a, out α (outer α k T F) N ω a ∂ν)^2 ∂P := by
  apply lintegral_congr_ae
  filter_upwards [ae_finitize_eq hN] with ω hω
  simp only [Ordered.I_succ,hω,out,outer]

omit [IsSFiniteKernel N] [SigmaFinite ν] [IsProbabilityMeasure P] in
theorem fourthMoment_free (α : ℝ) (k : ℕ) (ht : Measurable T) (hf : Measurable (uncurry F)) :
    (∫⁻ ω, (∫⁻ a, row α (outer α k T F) N ω a ∂ν)^2 ∂P) =
      fourthMoment N P α (ν.prod (intensity d α)) k (fun v => v.2.1) (cut T F) := by
  have h := outer_joint α k ht hf
  apply lintegral_congr
  intro ω
  have hm : Measurable fun v : A × Jump d => outer α k T F v.1 v.2 (N ω) :=
    h.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  simp only [row,size]
  rw [← lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
  simp only [outer,step_cut]

omit [IsSFiniteKernel N] in
theorem fourthMoment_fixed (α : ℝ) (k : ℕ) (ht : Measurable T) (hf : Measurable (uncurry F)) :
    (∫⁻ v, (∫⁻ a, cell (outer α k T F) N v a ∂ν)^2 ∂P.prod (intensity d α)) =
      ∫⁻ z, fourthMoment N P α ν k (fun _ => z.1) (fun a => cut T F (a,z)) ∂intensity d α := by
  have hm := (outer_joint α k ht hf).cell_meas N
  rw [lintegral_prod_symm _ ((hm.lintegral_prod_right (ν := ν)).pow_const (2:ℕ)).aemeasurable]
  simp only [cell,outer,step_cut,fourthMoment]

theorem fourth_step (hN : SatisfiesMecke N P (intensity d α))
    (ht : Measurable T) (hf : Measurable (uncurry F))
    (hd : ∀ᵐ a ∂ν, Domain (simplex (intensity d α) (k+1) (T a)) (F a)) :
    fourthMoment N P α ν (k+1) T F ≤ 80 *
      (fourthMoment N P α (ν.prod (intensity d α)) k (fun v => v.2.1) (cut T F) +
       ∫⁻ z, fourthMoment N P α ν k (fun _ => z.1) (fun a => cut T F (a,z)) ∂intensity d α) := by
  rw [fourthMoment_succ hN, ← fourthMoment_free α k ht hf, ← fourthMoment_fixed α k ht hf]
  exact fourth hN ν (outer_joint α k ht hf) (fun _ => Ordered.predictable_step)
    (hd.mono fun _ ha => Ordered.step_domain hN ha)

end Moment
end NonlinearEW.Positive
