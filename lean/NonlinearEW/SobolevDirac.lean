import NonlinearEW.SobolevBase

/-!
# Point masses in negative Sobolev space

In dimension D, a point mass belongs to H^{-q} when D < 2q. This is
proved using the distributional Fourier transform. The exact norm and
norm-continuity of the point-mass map follow in the same Fourier coordinates.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {q : ℝ}

/-- Dominated convergence for parameterized L² representatives. -/
lemma tendsto_L2 {A I : Type*} [MeasurableSpace A] {μ : Measure A}
    {l : Filter I} [l.IsCountablyGenerated] {f : I → A → ℂ} {g : A → ℂ}
    (hf : ∀ i, MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun i => f i z) l (𝓝 (g z))) {B : A → ℝ}
    (hi : Integrable B μ) (hb : ∀ᶠ i in l, ∀ᵐ z ∂μ, ‖f i z - g z‖^2 ≤ B z) :
    Tendsto (fun i => (hf i).toLp _) l (𝓝 (hg.toLp _)) := by
  have h : Tendsto (fun i => ∫ z, ‖f i z - g z‖^2 ∂μ) l (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun i => ((memLp_two_iff_integrable_sq_norm
        ((hf i).sub hg).aestronglyMeasurable).mp ((hf i).sub hg)).aestronglyMeasurable)
      ?_ hi ?_
    · filter_upwards [hb] with i hh
      filter_upwards [hh] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hz
    · filter_upwards [ht] with z hz
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        ((hz.sub (tendsto_const_nhds (x := g z))).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := h.sqrt
  rw [Real.sqrt_zero] at hh
  apply hh.congr
  intro i
  rw [← MemLp.toLp_sub]
  have he := norm_sq_L2 (((hf i).sub hg).toLp _)
  rw [integral_congr_ae (((hf i).sub hg).coeFn_toLp.mono fun z hz =>
    congrArg (fun a : ℂ => ‖a‖^2) hz)] at he
  simp only [Pi.sub_apply] at he
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- Recover a Sobolev representative from an explicit weighted Fourier transform. -/
def ofSpectrum {s : ℝ} (u : 𝓢'(E,ℂ)) (g : Lp ℂ 2 (volume : Measure E))
    (h : smulLeftCLM ℂ (fun z => ((1 + ‖z‖^2) ^ (s/2) : ℝ)) (𝓕 u) = g) : H^{s}(E) where
  toDistr := u
  toLp := 𝓕⁻ g
  bessel_toDistr_eq_toLp := by
    rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply, h,
      Lp.fourierInv_toTemperedDistribution_eq]

lemma spectrum_ofSpectrum {s : ℝ} (u : 𝓢'(E,ℂ)) (g : Lp ℂ 2 (volume : Measure E)) (h) :
    spectrum s (ofSpectrum u g h) = g := by
  rw [spectrum_apply]
  exact fourier_fourierInv_eq g

def plane (q : ℝ) (x z : E) : ℂ :=
  ((1 + ‖z‖^2) ^ (-q/2) : ℝ) * Complex.exp (((-2 * Real.pi * ⟪z,x⟫ : ℝ) : ℂ) * Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma plane_norm (q : ℝ) (x z : E) : ‖plane q x z‖ = (1 + ‖z‖^2) ^ (-q/2) := by
  rw [plane, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma plane_sq (q : ℝ) (x z : E) : ‖plane q x z‖^2 = (1 + ‖z‖^2) ^ (-q) := by
  rw [plane_norm, ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma plane_continuous (q : ℝ) : Continuous (fun p : E × E => plane q p.1 p.2) := by
  unfold plane
  have h : Continuous (fun p : E × E => (1 + ‖p.2‖^2) ^ (-q/2)) :=
    (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
      (fun p => Or.inl (show 1 + ‖p.2‖^2 ≠ 0 by positivity))
  exact (Complex.continuous_ofReal.comp h).mul (by fun_prop)

lemma weight_int (hq : (Module.finrank ℝ E : ℝ) < 2*q) :
    Integrable (fun z : E => (1 + ‖z‖^2) ^ (-q)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure E)) hq
  rwa [show -(2*q)/2 = -q by ring] at h

lemma plane_memLp (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) :
    MemLp (plane q x) 2 (volume : Measure E) := by
  have hp : Continuous (fun z : E => (x,z)) := by fun_prop
  have hc := (plane_continuous (E := E) q).comp hp
  change Continuous (plane q x) at hc
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp_rw [plane_sq]
  exact weight_int hq

lemma fourier_delta_weighted (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) :
    smulLeftCLM ℂ (fun z : E => ((1 + ‖z‖^2) ^ (-q/2) : ℝ)) (𝓕 (delta x)) =
      ((plane_memLp hq x).toLp _ : 𝓢'(E,ℂ)) := by
  ext ψ
  rw [smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply, delta_apply, SchwartzMap.fourier_coe,
    Real.fourier_eq', Lp.toTemperedDistribution_apply]
  have hg : HasTemperateGrowth (fun z : E => Complex.ofReal ((1 + ‖z‖^2) ^ (-q/2))) :=
    by fun_prop
  refine integral_congr_ae ?_
  filter_upwards [(plane_memLp hq x).coeFn_toLp] with z hz
  rw [hz, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [plane, smul_eq_mul]
  ring

/-- The actual Dirac distribution at x, as an element of H^{-q}. -/
def pointMass (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) : H^{-q}(E) :=
  ofSpectrum (delta x) ((plane_memLp hq x).toLp _) (fourier_delta_weighted hq x)

@[simp] lemma pointMass_apply (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) (ψ : 𝓢(E,ℂ)) :
    (pointMass hq x).toDistr ψ = ψ x := rfl

lemma pointMass_norm_sq (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) :
    ‖pointMass hq x‖^2 = ∫ z : E, (1 + ‖z‖^2) ^ (-q) := by
  rw [← (spectrum (-q)).norm_map (pointMass hq x), pointMass, spectrum_ofSpectrum, norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [(plane_memLp hq x).coeFn_toLp] with z hz
  rw [hz, plane_sq]

lemma pointMass_norm (hq : (Module.finrank ℝ E : ℝ) < 2*q) (x : E) :
    ‖pointMass hq x‖ = ‖pointMass hq 0‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((pointMass_norm_sq hq x).trans (pointMass_norm_sq hq 0).symm)

lemma pointMass_continuous (hq : (Module.finrank ℝ E : ℝ) < 2*q) :
    Continuous (pointMass hq) := by
  rw [(spectrum (-q)).isometry.isEmbedding.continuous_iff]
  simp only [Function.comp_def,pointMass,spectrum_ofSpectrum]
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_L2 (plane_memLp hq) (plane_memLp hq x) ?_ ((weight_int hq).const_mul 4) ?_
  · refine ae_of_all _ fun z => ?_
    have hp : Continuous (fun y : E => (y,z)) := by fun_prop
    exact ((plane_continuous (E := E) q).comp hp).tendsto x
  · refine Eventually.of_forall fun y => ae_of_all _ fun z => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    have he := plane_sq q x z
    rw [plane_norm] at he
    rw [plane_norm, plane_norm, ← he]
    exact le_of_eq (by ring)

end NonlinearEW.Sobolev
