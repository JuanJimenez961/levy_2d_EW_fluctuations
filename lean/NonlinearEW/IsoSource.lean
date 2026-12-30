import NonlinearEW.StableBasis
import NonlinearEW.Source.Gaussian.Isonormal
import NonlinearEW.Source.Gaussian.Carrier
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Independent standard Gaussians on the completed product probability space. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

variable {ι : Type*}

def product (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

instance (ι : Type*) : IsProbabilityMeasure (product ι) := by
  unfold product
  infer_instance

abbrev Sample (ι : Type*) := NullMeasurableSpace (ι → ℝ) (product ι)

def law (ι : Type*) : Measure (Sample ι) := (product ι).completion

instance (ι : Type*) : IsProbabilityMeasure (law ι) :=
  ⟨by change product ι Set.univ = 1; exact measure_univ⟩

instance (ι : Type*) : (law ι).IsComplete := by unfold law; infer_instance

def forget (ω : Sample ι) : ι → ℝ := ω

lemma forget_meas : Measurable (forget (ι:=ι)) :=
  (measurable_id (α:=ι → ℝ)).nullMeasurable.measurable' (μ:=product ι)

lemma forget_map : (law ι).map forget = product ι := by
  ext s hs
  rw [Measure.map_apply forget_meas hs]
  rfl

def normal (i : ι) (ω : Sample ι) : ℝ := forget ω i

lemma normal_meas (i : ι) : Measurable (normal i) :=
  (measurable_pi_apply i).comp forget_meas

lemma normal_law (i : ι) : HasLaw (normal i) (gaussianReal 0 1) (law ι) := by
  refine ⟨(normal_meas i).aemeasurable, ?_⟩
  change (law ι).map ((fun x : ι → ℝ => x i) ∘ forget) = _
  rw [← Measure.map_map (measurable_pi_apply i) forget_meas, forget_map]
  exact Measure.infinitePi_map_eval (fun _ : ι => gaussianReal 0 1) i

theorem independent : iIndepFun normal (law ι) :=
  (iIndepFun_iff_hasLaw_Pi_infinitePi normal_law forget_meas.aemeasurable).mpr
    ⟨forget_meas.aemeasurable,forget_map⟩

lemma normal_mem (i : ι) : MemLp (normal i) 2 (law ι) :=
  (normal_law i).memLp (memLp_id_gaussianReal' _ (by norm_num))

def coord (i : ι) : Lp ℝ 2 (law ι) := (normal_mem i).toLp (normal i)

lemma coord_ae (i : ι) : ⇑(coord i) =ᵐ[law ι] normal i := (normal_mem i).coeFn_toLp

lemma normal_mean (i : ι) : (∫ ω, normal i ω ∂law ι) = 0 := by
  have h := integral_id_gaussianReal (μ:=0) (v:=1)
  rw [← (normal_law i).map_eq, integral_map (normal_meas i).aemeasurable
    (by fun_prop)] at h
  exact h

lemma normal_sq (i : ι) : (∫ ω, normal i ω ^ 2 ∂law ι) = 1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    ← (normal_law i).map_eq, integral_map (normal_meas i).aemeasurable (by fun_prop)] at h
  simpa using h

theorem orthogonal : Orthonormal ℝ (coord (ι:=ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  calc
    _ = ∫ ω, normal j ω * normal i ω ∂law ι := by
      refine integral_congr_ae ?_
      filter_upwards [coord_ae i,coord_ae j] with ω hi hj
      rw [hi,hj,Real.inner_apply,mul_comm]
    _ = _ := by
      split_ifs with h
      · subst j
        simpa only [sq] using normal_sq i
      · change (∫ ω, (normal j * normal i) ω ∂law ι) = 0
        rw [(independent.indepFun (Ne.symm h)).integral_mul_eq_mul_integral
          (normal_meas j).aestronglyMeasurable (normal_meas i).aestronglyMeasurable,
          normal_mean, zero_mul]

end NonlinearEW.Canonical
