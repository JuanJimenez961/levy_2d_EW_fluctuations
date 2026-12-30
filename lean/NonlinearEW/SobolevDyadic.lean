import NonlinearEW.SobolevMeasurable

/-!
# Dyadic amplitude slices

For an integrable function of finite e-moment, 1 < e < 2, truncate at
height 2^k. Successive differences are in L¹ and L², with opposite
powers of the cutoff. Their ordinary Fourier transforms converge after
summing the slices.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

namespace Dyadic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {f : E → ℂ} {e : ℝ}

def trunc (f : E → ℂ) (k : ℕ) : E → ℂ :=
  {x | ‖f x‖ ≤ (2:ℝ)^k}.indicator f

def shell (f : E → ℂ) (k : ℕ) : E → ℂ := trunc f (k+1) - trunc f k

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma trunc_norm (f : E → ℂ) (k : ℕ) (x : E) : ‖trunc f k x‖ ≤ ‖f x‖ := by
  simp only [trunc,indicator,mem_ofPred_eq]; split <;> simp

lemma trunc_int (hf : Integrable f) (k : ℕ) : Integrable (trunc f k) := by
  have hs : NullMeasurableSet {x | ‖f x‖ ≤ (2:ℝ)^k} volume :=
    nullMeasurableSet_le hf.aemeasurable.norm aemeasurable_const
  exact hf.indicator₀ hs

lemma shell_int (hf : Integrable f) (k : ℕ) : Integrable (shell f k) :=
  (trunc_int hf (k+1)).sub (trunc_int hf k)

lemma trunc_L2 (hf : Integrable f) (k : ℕ) : MemLp (trunc f k) 2 volume := by
  have hi := trunc_int hf k
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.mul_const ((2:ℝ)^k)).mono' (hi.norm.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [trunc,indicator,mem_ofPred_eq]
  split
  · assumption
  · rw [norm_zero]; positivity

lemma shell_L2 (hf : Integrable f) (k : ℕ) : MemLp (shell f k) 2 volume :=
  (trunc_L2 hf (k+1)).sub (trunc_L2 hf k)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma shell_eq (f : E → ℂ) (k : ℕ) (x : E) :
    shell f k x = if (2:ℝ)^k < ‖f x‖ ∧ ‖f x‖ ≤ (2:ℝ)^(k+1) then f x else 0 := by
  have h : (2:ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [shell,Pi.sub_apply,trunc,indicator,mem_ofPred_eq]
  split_ifs <;> simp <;> grind

def mass (e : ℝ) (f : E → ℂ) := ∫ x, ‖f x‖^e

lemma mass_nn (e : ℝ) (f : E → ℂ) : 0 ≤ mass e f := integral_nonneg fun _ => by positivity

lemma first_sq (he₂ : e < 2) (hi : Integrable (fun x => ‖f x‖^e)) :
    (∫ x, ‖trunc f 0 x‖^2) ≤ mass e f := by
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (ae_of_all _ fun x => ?_)
  simp only [trunc,indicator,mem_ofPred_eq,pow_zero]
  split
  next h =>
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h he₂.le (by norm_num)
  next => rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity

lemma shell_one (he : 1 < e) (hi : Integrable (fun x => ‖f x‖^e)) (k : ℕ) :
    (∫ x, ‖shell f k x‖) ≤ ((2:ℝ)^k)^(1-e) * mass e f := by
  rw [mass,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.const_mul _) (ae_of_all _ fun x => ?_)
  simp only [shell_eq]
  split
  next h =>
    have h₀ : 0 < ‖f x‖ := lt_trans (by positivity) h.1
    calc
      _ = ‖f x‖^(1-e) * ‖f x‖^e := by rw [← Real.rpow_add h₀,sub_add_cancel,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) h.1.le (by linarith)) (by positivity)
  next => rw [norm_zero]; positivity

lemma shell_two (he : 1 < e) (he₂ : e < 2) (hi : Integrable (fun x => ‖f x‖^e)) (k : ℕ) :
    (∫ x, ‖shell f k x‖^2) ≤ 2 * ((2:ℝ)^k)^(2-e) * mass e f := by
  rw [mass,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (hi.const_mul _) (ae_of_all _ fun x => ?_)
  simp only [shell_eq]
  split
  next h =>
    have h₀ : 0 < ‖f x‖ := lt_trans (by positivity) h.1
    have h₂ := Real.rpow_le_rpow h₀.le h.2 (sub_nonneg.mpr he₂.le)
    rw [pow_succ',Real.mul_rpow (by norm_num) (by positivity)] at h₂
    calc
      _ = ‖f x‖^(2-e) * ‖f x‖^e := by rw [← Real.rpow_add h₀,sub_add_cancel,Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) (by positivity))) (by positivity)
  next => rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity

lemma trunc_fft (hf : Integrable f) (z : E) :
    Tendsto (fun k => 𝓕 (trunc f k) z) atTop (𝓝 (𝓕 f z)) := by
  simp_rw [Real.fourier_eq']
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun k => ?_) hf.norm (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (by fun_prop :
      Measurable (fun x => Complex.exp ((↑(-2 * Real.pi * ⟪x,z⟫) * Complex.I)))).aestronglyMeasurable.smul
      (trunc_int hf k).aestronglyMeasurable
  · simp only [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact trunc_norm f k x
  · apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop ‖f x‖)] with k hk
    simp only [trunc,indicator,mem_ofPred_eq,ite_eq_left hk]

end Dyadic
end NonlinearEW.Sobolev
