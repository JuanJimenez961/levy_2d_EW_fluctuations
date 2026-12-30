import NonlinearEW.CoupledFirstStrict

/-!
# Identification for any finite grid

After summing over the cells, the first order is independent of the
number of cells. Both random variables below use the given Mecke noise.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.CoupledFirst
open NonlinearEW.Positive
open Real
variable {α β κ L b T H U r l a : ℝ} {B : Test 2}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Kernel Ω Z} [IsSFiniteKernel N] {X : Ω → ℝ}

def normalizer (α β κ : ℝ) := (√(κ*(2-α)))⁻¹ * β

theorem term_sum (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (hα : 1 < α) (g : Control T B.val H U) (ht : 0 ≤ T)
    (hB : supported T B) (J : ℕ) [NeZero J] :
    (∑ j : Fin J, (h.square g (segment ht j) le_rfl 0).variableL2 hN) =
      β • smallIntegral hN B T hα h.upper (cap_pos h) := by
  let μ := Ordered.simplex (intensity 2 α) 1 T
  let F (j : Fin J) := (h.square g (segment ht j) le_rfl 0).lp.toLp _
  let K := (clipped_square B T hα h.upper (cap_pos h)).lp
  have he : (∑ j, F j) = β • K.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ F,Lp.coeFn_smul β (K.toLp _),
      K.coeFn_toLp,ae_all_iff.mpr (fun j : Fin J =>
        (h.square g (segment ht j) le_rfl 0).lp.coeFn_toLp),grid_path h ht hB J]
      with p hp hv hw hz hq
    rw [hp,hv,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hw,← hq]
    exact Finset.sum_congr rfl fun j _ => hz j
  have hv := congrArg (Ordered.integralL2 hN 1 T) he
  rw [map_sum,map_smul] at hv
  exact hv

/-- Identification of the normalized one-vertex grid restriction with
the compensated integral of the signed test at its exact mark cap. -/
theorem restricted_eq (hN : SatisfiesMecke N P (intensity 2 α))
    (h : Setup α β κ L b) (hα : 1 < α) (g : Control T B.val H U) (ht : 0 ≤ T)
    (hB : supported T B) (J : ℕ) [NeZero J] :
    restricted hN h g ht 1 J =ᵐ[P] fun ω =>
      normalizer α β κ * smallIntegral hN B T hα h.upper (cap_pos h) ω := by
  let F (j : Fin J) := (h.square g (segment ht j) le_rfl 0).variableL2 hN
  have he : (∑ j, F j) = β • smallIntegral hN B T hα h.upper (cap_pos h) :=
    term_sum hN h hα g ht hB J
  have hs := Lp.coeFn_finsetSum Finset.univ F
  rw [he] at hs
  filter_upwards [hs.symm.trans (Lp.coeFn_smul β _)] with ω hω
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,F] at hω
  simp only [restricted,part,block,Finset.sum_range_one,term,← Finset.mul_sum,
    hω,normalizer,mul_assoc]

end NonlinearEW.CoupledFirst
