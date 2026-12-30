import NonlinearEW.IsoSeries

/-! A Gaussian family on an arbitrary real Hilbert space. All finite projections are Gaussian. -/
open MeasureTheory ProbabilityTheory StablePAM Set Filter Function LevyIntegration
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section
namespace NonlinearEW.Canonical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

structure Family (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  W : E →ₗᵢ[ℝ] Lp ℝ 2 P
  gaussian : ∀ x, P.map (W x) = gaussianReal 0 (Real.toNNReal (‖x‖ ^ 2))

def fromBasis {ι : Type*} (b : HilbertBasis ι ℝ E) : Family E (law ι) where
  W := (series ι).comp b.repr.toLinearIsometry
  gaussian x := by
    change (law ι).map (series ι (b.repr x)) = _
    rw [series_law,LinearIsometryEquiv.norm_map]

namespace Family
variable (f : Family E P)
omit [IsProbabilityMeasure P] in
lemma meas (x : E) : Measurable ⇑(f.W x) :=
  (Lp.stronglyMeasurable _).measurable

omit [IsProbabilityMeasure P] in
lemma law_at (x : E) : HasGaussianLaw ⇑(f.W x) P :=
  HasLaw.hasGaussianLaw (μ:=gaussianReal 0 (Real.toNNReal (‖x‖ ^ 2)))
    ⟨(f.meas x).aemeasurable, f.gaussian x⟩

omit [IsProbabilityMeasure P] in
lemma mean (x : E) : (∫ ω, f.W x ω ∂P) = 0 := by
  have h := integral_id_gaussianReal (μ:=0) (v:=Real.toNNReal (‖x‖ ^ 2))
  rw [← f.gaussian x, integral_map (f.meas x).aemeasurable (by fun_prop)] at h
  exact h

lemma cov (x y : E) : covariance (f.W x) (f.W y) P = ⟪x,y⟫ := by
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),f.mean x,zero_mul,sub_zero,
    ← f.W.inner_map_map,L2.inner_def]
  simp only [Real.inner_apply,Pi.mul_apply]

omit [IsProbabilityMeasure P] in
lemma project {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) :
    ⇑(f.W (∑ i, c i • x i)) =ᵐ[P] fun ω => ∑ i, c i * f.W (x i) ω := by
  rw [map_sum]
  simp only [map_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • f.W (x i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (f.W (x i)))] with ω h hw
  rw [h, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hw i

omit [IsProbabilityMeasure P] in
lemma finite {ι : Type*} [Fintype ι] (x : ι → E) :
    HasGaussianLaw (fun ω i => f.W (x i) ω) P := by
  classical
  have hm : Measurable (fun ω i => f.W (x i) ω) := Measurable.of_eval fun i => f.meas (x i)
  refine ⟨hm.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  let c (i : ι) := L (Pi.single i 1)
  have h (y : ι → ℝ) : L y = ∑ i, c i * y i := by
    calc
      _ = L (∑ i, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have he : (Pi.single i (y i) : ι → ℝ) = y i • (Pi.single i (1:ℝ) : ι → ℝ) := by
          ext j
          by_cases h : j = i
          · simp [h]
          · simp [Pi.single_eq_of_ne h]
        rw [he,map_smul,smul_eq_mul,mul_comm]
  rw [Measure.map_map L.continuous.measurable hm]
  apply HasGaussianLaw.isGaussian_map
  exact (f.law_at _).congr ((f.project x c).trans (Eventually.of_forall fun ω => (h _).symm))

omit [IsProbabilityMeasure P] in
lemma process {ι : Type*} (x : ι → E) :
    IsGaussianProcess (fun i => ⇑(f.W (x i))) P :=
  ⟨fun s => f.finite (fun i : s => x i)⟩

end Family

end NonlinearEW.Canonical
