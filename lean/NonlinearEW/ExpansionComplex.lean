import NonlinearEW.ExpansionWave

/-! Real and imaginary parts of the mixed characteristic function. -/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonlinearEW.Sharp.Expansion
open NonlinearEW.White NonlinearEW.White.Profile

open Complex
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y J S : Ω → ℝ}

def phase (u x : ℝ) : ℂ := Complex.exp ((↑(u*x):ℂ) * I)

lemma phase_split (u x : ℝ) :
    phase u x = (↑(Real.cos (u*x)):ℂ) + ↑(Real.sin (u*x)) * I :=
  Complex.exp_ofReal_mul_I _

lemma phase_int (u : ℝ) (hy : AEMeasurable Y P) :
    Integrable (fun ω => phase u (Y ω)) P := by
  have hc : Continuous (phase u) := by unfold phase; fun_prop
  exact (integrable_const (1:ℝ)).mono'
    (hc.measurable.comp_aemeasurable hy).aestronglyMeasurable
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

def complexError (P : Measure Ω) (u : ℝ) (Y J S : Ω → ℝ) : ℂ :=
  (∫ ω, phase u (Y ω) ∂P) - (∫ ω, phase u (J ω) ∂P)
  - I * u * (∫ ω, phase u (J ω) * ↑(S ω) ∂P)
  + (↑u : ℂ)^2/2 * (∫ ω, phase u (J ω) * ↑(S ω)^2 ∂P)

lemma int_mix (u : ℝ) (hj : AEMeasurable J P)
    (hs : Integrable S P) :
    Integrable (fun ω => phase u (J ω) * ↑(S ω)) P := by
  have hm := (phase_int u hj).aestronglyMeasurable
  exact (hs.ofReal (𝕜:=ℂ)).bdd_mul hm (c:=1)
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

omit [IsProbabilityMeasure P] in
lemma int_re {F : Ω → ℂ} (hi : Integrable F P) :
    (∫ ω, F ω ∂P).re = ∫ ω, (F ω).re ∂P := (integral_re hi).symm

omit [IsProbabilityMeasure P] in
lemma int_im {F : Ω → ℂ} (hi : Integrable F P) :
    (∫ ω, F ω ∂P).im = ∫ ω, (F ω).im ∂P := (integral_im hi).symm

lemma parts (u : ℝ) (hy : AEMeasurable Y P) (hj : AEMeasurable J P) (hs : MemLp S 2 P) :
    (complexError P u Y J S).re = error P (wave u 0) (first u 0) (curvature u 0) Y J S ∧
    (complexError P u Y J S).im = error P (wave u (Real.pi/2)) (first u (Real.pi/2))
      (curvature u (Real.pi/2)) Y J S := by
  have h₀ := phase_int u hy
  have h₁ := phase_int u hj
  have h₂ := int_mix u hj (hs.integrable (by norm_num))
  have h₃ : Integrable (fun ω => phase u (J ω) * (↑(S ω):ℂ)^2) P := by
    simpa only [Complex.ofReal_pow] using
      int_mix u hj ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs)
  simp only [complexError,add_re,add_im,sub_re,sub_im,mul_re,mul_im,int_re h₀,int_im h₀,
    int_re h₁,int_im h₁,int_re h₂,int_im h₂,int_re h₃,int_im h₃,ofReal_re,ofReal_im,I_re,I_im]
  simp only [ofReal_re,ofReal_im,
    ← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, phase,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,
    error,wave,first,curvature,Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two]
  have he₁ (ω) : S ω * (-u * Real.sin (u * J ω)) =
      -u * (Real.sin (u * J ω) * S ω) := by ring
  have he₂ (ω) : S ω * (-u * -Real.cos (u * J ω)) =
      u * (Real.cos (u * J ω) * S ω) := by ring
  have he₃ (ω) (v : ℝ) : S ω ^ 2 / 2 * (-(u^2) * v) =
      -(u^2)/2 * (v * S ω ^ 2) := by ring
  simp only [he₁,he₂,he₃,integral_const_mul]
  constructor <;> ring

end NonlinearEW.Sharp.Expansion
