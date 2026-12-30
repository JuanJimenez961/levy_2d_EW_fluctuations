import NonlinearEW.SobolevDirac

/-!
# Negative Sobolev representatives of functions

For integrable functions we work with the ordinary pointwise Fourier
integral. We prove it agrees almost everywhere with the unitary transform
on the intersection with L². An explicit frequency split interpolates
between an L¹ bound and Plancherel, with an arbitrary splitting scale.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {f : E → ℂ} {r q : ℝ}

lemma continuous_fft (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hf

lemma integral_fft (hf : Integrable f) (ψ : 𝓢(E,ℂ)) :
    (∫ z, 𝓕 ψ z • f z) = ∫ z, ψ z • 𝓕 f z := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner ψ.integrable hf

lemma fft_ae (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp _) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    (continuous_fft hf).locallyIntegrable
  intro g hg hc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have h₂' : ContDiff ℝ (⊤:ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ := h₁.toSchwartzMap h₂'
  calc
    _ = ((𝓕 (h₂.toLp _) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E,ℂ)) ψ := by simp [ψ]
    _ = ∫ x, 𝓕 ψ x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => by simp only [hx])
    _ = _ := by rw [integral_fft hf]; simp [ψ]

lemma memLp_fft (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume :=
  (Lp.memLp (𝓕 (h₂.toLp _) : Lp ℂ 2 (volume : Measure E))).ae_eq (fft_ae hf h₂)

lemma fft_plancherel (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    (∫ z, ‖𝓕 f z‖^2) = ∫ x, ‖f x‖^2 := by
  have he := congrArg (fun t : ℝ => t^2) (Lp.norm_fourier_eq (h₂.toLp _))
  simp only [norm_sq_L2] at he
  rw [integral_congr_ae ((fft_ae hf h₂).mono fun z hz => congrArg (fun a : ℂ => ‖a‖^2) hz),
    integral_congr_ae (h₂.coeFn_toLp.mono fun x hx => congrArg (fun a : ℂ => ‖a‖^2) hx)] at he
  exact he

def weighted (r : ℝ) (f : E → ℂ) (z : E) : ℂ :=
  ((1 + ‖z‖^2) ^ (-r/2) : ℝ) • 𝓕 f z

lemma continuous_weighted (hf : Integrable f) (r : ℝ) : Continuous (weighted r f) :=
  ((continuous_const.add (continuous_id.norm.pow 2)).rpow_const
    (fun z => Or.inl (show 1 + ‖z‖^2 ≠ 0 by positivity))).smul (continuous_fft hf)

lemma weighted_sq (r : ℝ) (f : E → ℂ) (z : E) :
    ‖weighted r f z‖^2 = (1 + ‖z‖^2)^(-r) * ‖𝓕 f z‖^2 := by
  rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,
    ← Real.rpow_mul_natCast (by positivity)]
  congr 2
  push_cast
  ring

lemma weighted_memLp (hr : 0 ≤ r) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (weighted r f) 2 volume := by
  refine (memLp_fft hf h₂).mono (continuous_weighted hf r).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [weighted,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (by simp) (by linarith))

def represent (hf : Integrable f) (h : MemLp (weighted r f) 2 volume) : H^{-r}(E) :=
  ofSpectrum (hf.toL1 _) (h.toLp _) (by
    ext ψ
    rw [smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
    have hg : HasTemperateGrowth (fun z : E => Complex.ofReal ((1 + ‖z‖^2) ^ (-r/2))) :=
      by fun_prop
    let φ := SchwartzMap.smulLeftCLM ℂ (fun z : E =>
      Complex.ofReal ((1 + ‖z‖^2) ^ (-r/2))) ψ
    calc
      _ = ∫ x, 𝓕 φ x • f x :=
        integral_congr_ae (hf.coeFn_toL1.mono fun x hx => by rw [hx])
      _ = _ := by
        rw [integral_fft hf]
        refine integral_congr_ae (h.coeFn_toLp.mono fun z hz => ?_)
        dsimp only
        rw [hz,weighted,show φ z = _ from SchwartzMap.smulLeftCLM_apply_apply hg ψ z]
        simp only [smul_eq_mul,Complex.real_smul]
        ring)

lemma represent_test (hf : Integrable f) (h : MemLp (weighted r f) 2 volume) (ψ : 𝓢(E,ℂ)) :
    test (-r) ψ (represent hf h) = ∫ x, ψ x • f x := by
  change (hf.toL1 _ : 𝓢'(E,ℂ)) ψ = _
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hf.coeFn_toL1.mono fun x hx => by simp only [hx])

lemma represent_spectrum (hf : Integrable f) (h : MemLp (weighted r f) 2 volume) :
    spectrum (-r) (represent hf h) = h.toLp _ := spectrum_ofSpectrum _ _ _

lemma represent_norm_sq (hf : Integrable f) (h : MemLp (weighted r f) 2 volume) :
    ‖represent hf h‖^2 = ∫ z, (1 + ‖z‖^2)^(-r) * ‖𝓕 f z‖^2 := by
  rw [← (spectrum (-r)).norm_map (represent hf h),represent_spectrum,norm_sq_L2]
  exact integral_congr_ae (h.coeFn_toLp.mono fun z hz => by simp only [hz,weighted_sq])
lemma represent_le_L2 (hr : 0 ≤ r) (hf : Integrable f) (h₂ : MemLp f 2 volume) :
    ‖represent hf (weighted_memLp hr hf h₂)‖^2 ≤ ∫ x, ‖f x‖^2 := by
  rw [represent_norm_sq,← fft_plancherel hf h₂]
  have hi := memLp_fft hf h₂
  refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
    (ae_of_all _ fun z => ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (by simp) (by linarith))

lemma split_weight {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (hr : 0 ≤ r) (hq : r ≤ q) :
    u ^ (-r) ≤ w^(r-q) * u^(-q) + w^r := by
  rcases le_total u w⁻¹ with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ = u^(q-r) * u^(-q) := by rw [← Real.rpow_add hu]; congr 1; ring
      _ ≤ (w⁻¹)^(q-r) * u^(-q) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hu.le h (by linarith)) (by positivity)
      _ = _ := by rw [Real.inv_rpow hw.le, ← Real.rpow_neg hw.le,neg_sub]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ (w⁻¹)^(-r) := Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
      _ = _ := by rw [Real.inv_rpow hw.le,Real.rpow_neg hw.le,inv_inv]

/-- The split scale w is arbitrary. For heat kernels one takes the time lag. -/
theorem represent_split (hr : 0 ≤ r) (hf : Integrable f) (h₂ : MemLp f 2 volume)
    (hq : r ≤ q) (hd : (Module.finrank ℝ E : ℝ) < 2*q) {w : ℝ} (hw : 0 < w) :
    ‖represent hf (weighted_memLp hr hf h₂)‖^2 ≤
      w^(r-q) * (∫ z : E, (1 + ‖z‖^2)^(-q)) * (∫ x, ‖f x‖)^2 +
      w^r * (∫ x, ‖f x‖^2) := by
  have hi := memLp_fft hf h₂
  have ha := ((weight_int hd).const_mul (w^(r-q))).mul_const ((∫ x, ‖f x‖)^2)
  have hb := ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).const_mul (w^r)
  rw [represent_norm_sq,← fft_plancherel hf h₂,← integral_const_mul,← integral_mul_const,
    ← integral_const_mul,← integral_add ha hb]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (ha.add hb)
    (ae_of_all _ fun z => ?_)
  calc
    _ ≤ (w^(r-q) * (1 + ‖z‖^2)^(-q) + w^r) * ‖𝓕 f z‖^2 :=
      mul_le_mul_of_nonneg_right (split_weight (by positivity) hw hr hq) (sq_nonneg _)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (Real.norm_fourier_le_integral_norm f z) 2) (by positivity)) _

end NonlinearEW.Sobolev
