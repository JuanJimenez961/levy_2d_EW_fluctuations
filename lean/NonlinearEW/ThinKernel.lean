import NonlinearEW.ThinNoise

/-! The change of variables acts separately on the compensator and on
every factor of an ordered heat-kernel chain. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a c : ℝ}

lemma scaled_weight (β a z : ℝ) (hc : 0 < c) :
    weightTop β a (c*z) = weightTop (β*c) (a/c) z := by
  simp only [weightTop,indicator,mem_Ioi,div_lt_iff₀' hc,mul_assoc]

lemma scaled_mass (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c) :
    massTop α (β*c) (a/c) = c^α * massTop α β a := by
  have h := lintegral_weightTop hα (mul_nonneg hβ hc.le) (div_pos ha hc)
  simp_rw [← scaled_weight β a _ hc] at h
  have h' : Measurable (fun z : ℝ => c*z) := by fun_prop
  rw [← lintegral_map (measurable_weightTop β a) h',
    map_mul_levyMeasure (zero_le_one.trans hα.le) hc,lintegral_smul_measure,smul_eq_mul,
    lintegral_weightTop hα hβ ha,← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le α)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (massTop_nonneg hα (mul_nonneg hβ hc.le) (div_pos ha hc))
    (mul_nonneg (Real.rpow_nonneg hc.le α) (massTop_nonneg hα hβ ha))).mp h.symm

lemma scaled_chain (m : Measure Profile.Z) [SFinite m] (β a : ℝ) (hc : 0 < c)
    (n : ℕ) (q : SpaceTime 2) :
    chain heat (weightTop β a) 0 Profile.flat.val (m.map (scalePoint hc)) n q =
      chain heat (weightTop (β*c) (a/c)) 0 Profile.flat.val m n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [chain]
    have hl : Measurable (link heat (weightTop β a) 0 q) := by
      simpa only [comp_def] using
        (measurable_link heat _ 0 (measurable_heat (d:=2)) (measurable_weightTop β a)).comp
          (show Measurable (fun z : Profile.Z => (q,z)) by fun_prop)
    have hi := measurable_chain heat _ 0 _ (measurable_heat (d:=2)) (measurable_weightTop β a)
      Profile.flat.heatFlow.measurable (m.map (scalePoint hc)) n
    have hj : Measurable (fun z : Profile.Z => (z.1,z.2.1)) := by fun_prop
    refine (lintegral_map (hl.mul (hi.comp hj)) (scalePoint hc).measurable).trans ?_
    refine lintegral_congr fun z => ?_
    change link heat (weightTop β a) 0 q (z.1,z.2.1,c*z.2.2) *
      chain heat _ _ _ _ n (z.1,z.2.1) = _
    rw [ih]
    simp only [link,scaled_weight β a _ hc]

lemma scaled_top (hα : 1 < α) (hβ : 0 ≤ β) (ha : 0 < a) (hc : 0 < c)
    (m : Measure Profile.Z) [SFinite m] (q : SpaceTime 2) :
    sol heat (weightTop β a) 0 Profile.flat.val (c^α * massTop α β a) (m.map (scalePoint hc)) q =
      Profile.flat.top α (β*c) (a/c) m q := by
  rw [← scaled_mass hα hβ ha hc]
  simp only [Profile.top,sol,scaled_chain m β a hc]

end NonlinearEW.Thinning
