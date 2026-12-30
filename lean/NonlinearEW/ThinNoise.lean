import PoissonRM.IndependentSplit
import PoissonRM.Transport
import PoissonRM.SigmaFinite
import StablePAM.Solution.TwoSources
import StablePAM.Comparison.ComparisonMarks
import NonlinearEW.PastCollapse
import NonlinearEW.Cutoff

/-! A decomposition of stable white noise. A factor c in jump sizes
acts as the factor c^α in the intensity. The remainder is independent. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Thinning
open NonlinearEW.White
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Kernel Ω Profile.Z} [IsSFiniteKernel N] {α β a c : ℝ}

def scalePoint (hc : 0 < c) : Profile.Z ≃ᵐ Profile.Z :=
  (MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl (Space 2)).prodCongr (MeasurableEquiv.mulLeft₀ c hc.ne'))

def part (α r : ℝ) : Measure Profile.Z :=
  volume.prod (volume.prod (ENNReal.ofReal r • levyMeasure α))

instance partSFinite (α r : ℝ) : SFinite (part α r) := by
  unfold part
  infer_instance

lemma part_add (hα : 0 ≤ α) (hc : 0 < c) (hc' : c ≤ 1) :
    part α (c^α) + part α (1 - c^α) = intensity 2 α := by
  have hp := Real.rpow_nonneg hc.le α
  have hu := Real.rpow_le_one hc.le hc' hα
  rw [part,part,← Measure.prod_add,← Measure.prod_add,← add_smul,
    ← ENNReal.ofReal_add hp (sub_nonneg.mpr hu),add_sub_cancel,ENNReal.ofReal_one,one_smul]
  rfl

lemma mapped (hα : 0 ≤ α) (hc : 0 < c) :
    (intensity 2 α).map (scalePoint hc) = part α (c^α) := by
  have hm : Measurable (fun z : ℝ => c*z) := by fun_prop
  change ((volume : Measure ℝ).prod ((volume : Measure (Space 2)).prod (levyMeasure α))).map
      (Prod.map id (Prod.map id (fun z : ℝ => c*z))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,Measure.map_id,
    map_mul_levyMeasure hα hc]
  rfl

omit [IsSFiniteKernel N] [IsProbabilityMeasure P] in
lemma part_mecke (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 0 ≤ α) (hc : 0 < c) :
    SatisfiesMecke (N.map (scalePoint hc)) P (part α (c^α)) := by
  rw [← mapped hα hc]
  exact satisfiesMecke_map hN _

def pairNoise {E : Type*} [MeasurableSpace E] (N : Kernel Ω Profile.Z) (M : Kernel E Profile.Z)
    (hc : 0 < c) : Kernel (Ω × E) Profile.Z :=
  (N.map (scalePoint hc)).comap Prod.fst measurable_fst + M.comap Prod.snd measurable_snd

instance pairNoise_sFinite {E : Type*} [MeasurableSpace E] (M : Kernel E Profile.Z)
    [IsSFiniteKernel M] (hc : 0 < c) : IsSFiniteKernel (pairNoise N M hc) := by
  unfold pairNoise
  infer_instance

lemma paired {E : Type*} [MeasurableSpace E] {M : Kernel E Profile.Z} [IsSFiniteKernel M]
    {Q : Measure E} [IsProbabilityMeasure Q]
    (hN : SatisfiesMecke N P (intensity 2 α)) (hα : 0 ≤ α) (hc : 0 < c) (hc' : c ≤ 1)
    (hM : SatisfiesMecke M Q (part α (1-c^α))) :
    SatisfiesMecke (pairNoise N M hc) (P.prod Q) (intensity 2 α) := by
  rw [← part_add hα hc hc']
  exact satisfiesMecke_independent_add (part_mecke hN hα hc) hM

end NonlinearEW.Thinning
