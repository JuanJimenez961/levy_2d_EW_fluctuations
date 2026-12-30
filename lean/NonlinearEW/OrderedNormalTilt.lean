import NonlinearEW.OrderedTensor

/-!
# Gaussian exponential factors

We compute the second and mixed moments of the linear factor and
its exponential counterpart from the Gaussian moment generating
function and its derivative.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Ordered
open NonlinearEW.Positive (push rest)
namespace Rate
open Real
open NonlinearEW.Positive.Normal (v q Centered v_nn q_nn target)
open IndependentArray (logLaw)
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Ω → ℝ} {W Z : Ξ → ℝ} {f : ℝ → ℝ} {A B c d e : ℝ}
variable {ι : Type*} {T : ι → Ω → ℝ} {N : ι → Ξ → ℝ} {a r : ι → ℝ}

def normal (A : ℝ) := gaussianReal 0 A.toNNReal

instance (A : ℝ) : IsProbabilityMeasure (normal A) := by unfold normal; infer_instance

lemma normal_zero : normal 0 = Measure.dirac 0 := by simp [normal]

lemma normal_map (hA : 0 ≤ A) :
    (gaussianReal 0 1).map (fun x : ℝ => √A*x) = normal A := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one,normal]
  congr 1
  exact NNReal.eq (by simp [NNReal.coe_mk,sq_sqrt hA,Real.coe_toNNReal _ hA])

lemma target_eq (hA : 0 ≤ A) (hf : Measurable f) :
    target (√A) f = ∫ x, f x ∂normal A := by
  rw [← normal_map hA,integral_map (by fun_prop) hf.aestronglyMeasurable]
  rfl

lemma normal_second (hA : 0 ≤ A) : v (normal A) id = A := by
  have hh := variance_id_gaussianReal (μ:=0) (v:=A.toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at hh
  simpa only [v,id,integral_id_gaussianReal,sub_zero,normal,Real.coe_toNNReal _ hA] using hh

lemma normal_mem (A : ℝ) : MemLp id 2 (normal A) := by
  simpa only [normal,ENNReal.coe_ofNat] using
    (memLp_id_gaussianReal (μ:=0) (v:=A.toNNReal) 2)

lemma normal_energy (hA : 0 ≤ A) : Energy (normal A) (fun x => 1+x) A := by
  have hs : MemLp (fun x => x) 2 (normal A) := normal_mem A
  have hi : Integrable (fun x => x) (normal A) := gaussian_int _
  have he (x : ℝ) : (1+x)^2 = (1+2*x)+x^2 := by ring
  refine ⟨measurable_const.add measurable_id,(memLp_const _).add hs,?_⟩
  have hx : (∫ x, x ^ 2 ∂normal A) = A := normal_second hA
  have hz : (∫ x, x ∂normal A) = 0 := integral_id_gaussianReal
  simp only [v,he]
  rw [integral_add ((integrable_const _).fun_add (hi.const_mul _)) hs.integrable_sq,
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,hz,hx]
  simp

def tilt (A x : ℝ) := exp (x-A/2)

lemma tilt_meas (A : ℝ) : Measurable (tilt A) := by unfold tilt; fun_prop

lemma exp_integral {s r : ℝ} (hA : 0 ≤ A) :
    (∫ x, exp (s*x + r) ∂normal A) = exp (A*s^2/2+r) := by
  simp only [exp_add,integral_mul_const]
  have hh : (∫ x, exp (s*x) ∂normal A) = exp (A*s^2/2) := by
    change mgf id (gaussianReal 0 A.toNNReal) s = _
    simp only [mgf_id_gaussianReal,zero_mul,zero_add,Real.coe_toNNReal _ hA]
  rw [hh]

lemma exp_mem (A s r : ℝ) : MemLp (fun x => exp (s*x+r)) 2 (normal A) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have he (x : ℝ) : exp (s*x+r)^2 = exp ((2*s)*x)*exp (2*r) := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  simp_rw [he]
  exact (integrable_exp_mul_gaussianReal _).mul_const _

lemma tilt_mem (A : ℝ) : MemLp (tilt A) 2 (normal A) := by
  unfold tilt
  simpa only [one_mul,← sub_eq_add_neg] using exp_mem A 1 (-(A/2))

lemma tilt_second (hA : 0 ≤ A) : v (normal A) (tilt A) = exp A := by
  have he (x : ℝ) : tilt A x ^ 2 = exp (2*x+(-A)) := by
    rw [tilt,sq,← exp_add]
    congr 1
    ring
  simp only [v,he]
  rw [exp_integral hA]
  congr 1
  ring

lemma tilted_linear (hA : 0 ≤ A) :
    (∫ x, x * exp x ∂normal A) = A*exp (A/2) := by
  have hh := deriv_mgf (X:=id) (μ:=normal A) (t:=1) (by simp [normal])
  simp only [normal,mgf_id_gaussianReal,Real.coe_toNNReal _ hA,zero_mul,zero_add,
    id,one_mul] at hh
  rw [normal,← hh,_root_.deriv_exp (by fun_prop),deriv_div_const,
    deriv_fun_mul (by fun_prop) (by fun_prop),deriv_fun_pow (by fun_prop)]
  simp
  ring

theorem mixed (hA : 0 ≤ A) :
    (∫ x, (1+x) * tilt A x ∂normal A) = 1+A := by
  have hx : Integrable (fun x => exp x) (normal A) := by
    simpa [normal] using (integrable_exp_mul_gaussianReal (μ:=0) (v:=A.toNNReal) 1)
  have hl : MemLp (fun x => exp x) 2 (normal A) := by simpa using exp_mem A 1 0
  have hm : Integrable (fun x => x*exp x) (normal A) := (normal_mem A).integrable_mul hl
  have he : (∫ x, exp x ∂normal A) = exp (A/2) := by
    simpa using exp_integral (s:=1) (r:=0) hA
  simp only [tilt,exp_sub,← mul_div_assoc,add_mul,one_mul]
  rw [integral_div,integral_add hx hm,he,tilted_linear hA]
  field_simp

end Rate
end NonlinearEW.Ordered
