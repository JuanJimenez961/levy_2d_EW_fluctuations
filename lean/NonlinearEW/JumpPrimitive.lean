import StablePAM.Comparison.ComparisonItoChain
import StablePAM.Comparison.ComparisonItoJumps
import NonlinearEW.CellPassage

/-! Strict and closed cumulative integrals for a finite-variation predictable input. -/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator

abbrev Jump (d : ℕ) := Atom (Fin d → ℝ)
abbrev Env (d : ℕ) := Measure (Jump d)
abbrev Input (d : ℕ) := Jump d → Env d → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}

def before (α : ℝ) (j : Input d) (s : ℝ) (m : Env d) :=
  timePrelimit Prod.fst (finitize (intensity d α) m) (fun z => j z m) s -
  timePrelimit Prod.fst (intensity d α) (fun z => j z m) s

def current (α : ℝ) (j : Input d) (s : ℝ) (m : Env d) :=
  timePrimitive Prod.fst (finitize (intensity d α) m) (fun z => j z m) s -
  timePrimitive Prod.fst (intensity d α) (fun z => j z m) s

theorem before_meas (α : ℝ) (hj : Measurable (uncurry j)) :
    Measurable (uncurry (before α j)) := by
  let K : Kernel (ℝ × Env d) (Jump d) := (finitize (intensity d α)).comap Prod.snd measurable_snd
  let f := fun b : (ℝ × Env d) × Jump d => if b.2.1 < b.1.1 then j b.2 b.1.2 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.fst)
    (hj.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const
  have he (u : ℝ × Env d) (μ : Env d) :
      timePrelimit Prod.fst μ (fun z => j z u.2) u.1 = ∫ z, f (u,z) ∂μ := by
    rw [timePrelimit,← integral_indicator (measurable_fst measurableSet_Iio)]
    simp only [f,indicator,mem_preimage,mem_Iio]
  have H := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right' (ν:=intensity d α)).measurable
  have hh : uncurry (before α j) = (fun u => ∫ z, f (u,z) ∂K u) -
      (fun u => ∫ z, f (u,z) ∂intensity d α) := by
    funext u
    rw [uncurry,before,he,he]
    rfl
  rw [hh]
  exact H

theorem current_meas (α : ℝ) (hj : Measurable (uncurry j)) :
    Measurable (uncurry (current α j)) := by
  let K : Kernel (ℝ × Env d) (Jump d) := (finitize (intensity d α)).comap Prod.snd measurable_snd
  let f := fun b : (ℝ × Env d) × Jump d => if b.2.1 ≤ b.1.1 then j b.2 b.1.2 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_le measurable_snd.fst measurable_fst.fst)
    (hj.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const
  have he (u : ℝ × Env d) (μ : Env d) :
      timePrimitive Prod.fst μ (fun z => j z u.2) u.1 = ∫ z, f (u,z) ∂μ := by
    rw [timePrimitive,← integral_indicator (measurable_fst measurableSet_Iic)]
    simp only [f,indicator,mem_preimage,mem_Iic]
  have H := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable.sub
    (hf.stronglyMeasurable.integral_prod_right' (ν:=intensity d α)).measurable
  have hh : uncurry (current α j) = (fun u => ∫ z, f (u,z) ∂K u) -
      (fun u => ∫ z, f (u,z) ∂intensity d α) := by
    funext u
    rw [uncurry,current,he,he]
    rfl
  rw [hh]
  exact H

lemma before_dirac (α : ℝ) (hp : IsPredictableFun j) (x : Jump d) (s : ℝ) (m : Env d)
    (hs : s ≤ x.1) : before α j s (m + Measure.dirac x) = before α j s m := by
  let B := (Prod.fst : Jump d → ℝ) ⁻¹' Iio s
  have hB : MeasurableSet B := measurable_fst measurableSet_Iio
  obtain ⟨D,hD,he⟩ := finitize_add_dirac (intensity d α) m x
  have hz : D.restrict B = 0 := by
    rcases hD with rfl|rfl
    · exact Measure.restrict_zero B
    · rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hB]
      exact indicator_of_notMem (show x ∉ B from hs.not_gt) _
  have hj : EqOn (fun z => j z (m+Measure.dirac x)) (fun z => j z m) B :=
    fun _ h => hp _ _ _ ((show _ < s from h).le.trans hs)
  unfold before timePrelimit
  rw [he,Measure.restrict_add,hz,add_zero,setIntegral_congr_fun hB hj,setIntegral_congr_fun hB hj]

lemma increment (j : Input d) (α : ℝ) (m : Env d) (hf : finitize (intensity d α) m = m)
    (h₁ : Integrable (fun z => j z m) m)
    (h₂ : Integrable (fun z => j z m) (intensity d α)) (s : ℝ) :
    current α j s m - before α j s m = ∫ z in {z | z.1 = s}, j z m ∂m := by
  have hz : (intensity d α).restrict (Prod.fst ⁻¹' {s}) = 0 :=
    Measure.restrict_eq_zero.mpr (time_slice_null α s)
  rw [current,before,hf,sub_sub_sub_comm,timePrimitive_sub_prelimit measurable_fst h₁,
    timePrimitive_sub_prelimit measurable_fst h₂,hz,integral_zero_measure,sub_zero]
  rfl

end NonlinearEW.Compensator
