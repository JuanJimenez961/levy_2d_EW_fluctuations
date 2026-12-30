import NonlinearEW.JumpTest

/-!
# A compensated change of variables

Only values at deterministic times and integrals against the intensity
are used. The two time conventions coincide there. At a Poisson point the
difference between them is exactly the current jump.
-/
open MeasureTheory ProbabilityTheory StablePAM StablePAM.SectionFour Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Compensator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {N : Kernel Ω (Jump d)} [IsSFiniteKernel N] {α t T : ℝ} {j : Input d}

namespace Smooth
variable (V : Smooth)
attribute [local irreducible] current before

theorem path (hj : Admissible N P α j) (hN : SatisfiesMecke N P (intensity d α))
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, V.f (current α j t (N ω)) - V.f 0 =
      compInt (V.apply α t j) (intensity d α) (N ω) +
      ∫ z, V.gain α t j z (N ω) ∂intensity d α := by
  filter_upwards [hj.paths hN,ae_finitize_eq hN,hj.noise_time hN,hj.intensity_time hN,
    (V.apply_admissible hj t).paths hN,(V.linear_admissible hj t).paths hN] with ω hi hf ha hc hA hL
  let m := N ω
  let X := fun s => current α j s m
  let Y := fun s => before α j s m
  let S := (Prod.fst : Jump d → ℝ) ⁻¹' Ioc 0 t
  let f := fun z : Jump d => (V.strip t).secant z.1 (Y z.1) (X z.1) * j z m
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioc
  have hX (s) : X s = timePrimitive Prod.fst m (fun z => j z m) s -
      timePrimitive Prod.fst (intensity d α) (fun z => j z m) s := by
    simp only [X,m,current,hf]
  have hY (s) : Y s = timePrelimit Prod.fst m (fun z => j z m) s -
      timePrelimit Prod.fst (intensity d α) (fun z => j z m) s := by
    simp only [Y,m,before,hf]
  have hx : Measurable (fun z => j z m) := hj.meas.comp (measurable_id.prodMk measurable_const)
  have h := timePrimitive_change_of_variables measurable_fst hx hi.1 hi.2 ht (V.strip t) hX hY
  have hen : (∫ z in S, f z ∂m) = ∫ z, V.apply α t j z m ∂m := by
    rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [ha] with z hz
    change X z.1 - Y z.1 = j z m at hz
    by_cases hs : z.1 ∈ Ioc 0 t
    · have he := (V.strip t).secant_mul_sub (show z.1 ∈ Icc 0 t from ⟨hs.1.le,hs.2⟩) (Y z.1) (X z.1)
      rw [hz] at he
      rw [indicator_of_mem (show z ∈ S from hs)]
      change f z = V.delta t z.1 (Y z.1) (j z m)
      rw [delta,ite_eq_left hs,show Y z.1 + j z m = X z.1 by linarith]
      exact he
    simp only [indicator_of_notMem (show z ∉ S from hs),apply,delta,ite_eq_right hs]
  have hem : (∫ z in S, f z ∂intensity d α) = ∫ z, V.linear α t j z m ∂intensity d α := by
    rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hc] with z hz
    change X z.1 = Y z.1 at hz
    by_cases hs : z.1 ∈ Ioc 0 t
    · rw [indicator_of_mem (show z ∈ S from hs)]
      change f z = V.slope t z.1 (Y z.1) (j z m)
      rw [slope,ite_eq_left hs]
      unfold f
      rw [hz,WindowItoTest.secant_self]
      rfl
    simp only [indicator_of_notMem (show z ∉ S from hs),linear,slope,ite_eq_right hs]
  have h0 : X 0 = 0 := hj.current_zero _
  change V.f (X t)-V.f (X 0) = (∫ _ in Ioc 0 t, (0:ℝ)) +
    (∫ z in S, f z ∂m) - ∫ z in S, f z ∂intensity d α at h
  rw [h0,integral_zero,zero_add,hen,hem] at h
  have hg : (∫ z, V.gain α t j z (N ω) ∂intensity d α) =
      (∫ z, V.apply α t j z (N ω) ∂intensity d α) -
        ∫ z, V.linear α t j z (N ω) ∂intensity d α :=
    integral_sub hA.2 hL.2
  rw [hg,compInt, sub_add_sub_cancel]
  exact h

theorem identity (hj : Admissible N P α j) (hN : SatisfiesMecke N P (intensity d α))
    (ht : 0 < t) :
    Integrable (fun ω => V.f (current α j t (N ω))-V.f 0) P ∧
    (∫ ω, V.f (current α j t (N ω))-V.f 0 ∂P) =
      ∫ ω, ∫ z, V.gain α t j z (N ω) ∂intensity d α ∂P := by
  have hj' := V.apply_admissible hj t
  have h₁ := hj'.comp_integrable hN
  have h₂ := (V.gain_integrable hj t).integral_prod_left
  have he : (fun ω => V.f (current α j t (N ω))-V.f 0) =ᵐ[P]
      fun ω => compInt (V.apply α t j) (intensity d α) (N ω) +
        ∫ z, V.gain α t j z (N ω) ∂intensity d α := V.path hj hN ht
  refine ⟨(h₁.add h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_add h₁ h₂, hj'.comp_zero hN, zero_add]

end Smooth
end NonlinearEW.Compensator
