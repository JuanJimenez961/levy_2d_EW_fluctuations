import NonlinearEW.HilbertCountable
import NonlinearEW.GaussianWhite

/-!
# All finite tests on the countable Hilbert limit

The finite tests may use arbitrary linear functionals and repeat an index.
They have precisely the joint law of deterministic integrals against one
isonormal white noise, provided the deterministic kernels vanish outside
positive times.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace NonlinearEW.Hilbert

variable {d : ℕ} {κ ι : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, InnerProductSpace ℝ (E k)] [∀ k, CompleteSpace (E k)]
  [∀ k, MeasurableSpace (E k)] [∀ k, BorelSpace (E k)] [∀ k, SecondCountableTopology (E k)]
  [Fintype ι] {F : ∀ k, Input d (E k)} {μ : Measure (∀ k, E k)} [IsFiniteMeasure μ]

omit [∀ k, CompleteSpace (E k)] in
theorem FamilyLaw.joint_projection [DecidableEq ι] (h : FamilyLaw F μ)
    (j : ι → κ) (L : ∀ i, E (j i) →L[ℝ] ℝ) :
    μ.map (Joint.vector fun i x => L i (x (j i))) =
      multivariateGaussian 0 (Joint.gram fun i => (F (j i)).project (L i)) := by
  classical
  let s := Finset.univ.image j
  let j' : ι → s := fun i => ⟨j i,Finset.mem_image_of_mem j (Finset.mem_univ i)⟩
  have hm (i) : Measurable (fun x : ∀ k, E k => L i (x (j i))) :=
    (L i).continuous.measurable.comp (measurable_pi_apply _)
  apply Measure.ext_of_charFun
  funext r
  rw [Joint.vector_char hm, Joint.gaussian_vector_char]
  let M : PiLp 2 (fun k : s => E k) →L[ℝ] ℝ :=
    ∑ i, r i • ((L i).comp (PiLp.proj 2 (fun k : s => E k) (j' i)))
  have he (x : ∀ k, E k) : M (restrictVec s x) = ∑ i, r i * L i (x (j i)) := by
    simp only [M,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  have ht : ((Input.pi fun k : s => F k).project M).variance =
      (Joint.combined (fun i => (F (j i)).project (L i)) r.ofLp).variance := by
    apply NNReal.eq
    change (∫ q, _ ^ 2) = ∫ q, _ ^ 2
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    exact congrArg (fun t : ℝ => t^2) (he fun k => (F k).val q)
  have hr : Measurable (restrictVec (E := E) s) :=
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hm' := h s M
  rw [Measure.map_map M.continuous.measurable hr, ht, show M ∘ restrictVec s =
    (fun x => ∑ i, r i * L i (x (j i))) from funext he] at hm'
  rw [hm']

omit [∀ k, CompleteSpace (E k)] in
theorem FamilyLaw.white_projection (h : FamilyLaw F μ) (j : ι → κ)
    (L : ∀ i, E (j i) →L[ℝ] ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : LevyIntegration.Noise d P} (W : ξ.Isonormal)
    (hf : ∀ i, Transport.future ((F (j i)).project (L i))) :
    μ.map (Joint.vector fun i x => L i (x (j i))) =
      P.map (Joint.vector fun i => Transport.white W ((F (j i)).project (L i))) := by
  classical
  rw [h.joint_projection, Transport.white_joint_law W _ hf]

end NonlinearEW.Hilbert
