import NonlinearEW.SobolevConvolutionWeight

/-!
# Density in negative Bessel potential spaces and bounded multiplication on the dense image
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev
namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r : ℝ} {φ : Cutoff E}

def includeSchwartz (hr : 0 ≤ r) (f : 𝓢(E,ℂ)) : H^{-r}(E) :=
  represent f.integrable (weighted_memLp hr f.integrable (f.memLp 2))

lemma included (hr : 0 ≤ r) (f : 𝓢(E,ℂ)) : Represents f (includeSchwartz hr f) :=
  represents_of_weighted _ _

lemma lift_cancel (r : ℝ) (g : 𝓢(E,ℂ)) :
    weighted r ⇑(𝓕⁻ (liftWeight r g) : 𝓢(E,ℂ)) = ⇑g := by
  funext x
  rw [weighted,←SchwartzMap.fourier_coe,fourier_fourierInv_eq,liftWeight_apply,Complex.real_smul,
    ← mul_assoc,←Complex.ofReal_mul]
  change ((weight (-r) x * weight r x : ℝ) : ℂ) * g x = _
  rw [weight_cancel,Complex.ofReal_one,one_mul]

lemma spectrum_included (hr : 0 ≤ r) (g : 𝓢(E,ℂ)) :
    spectrum (-r) (includeSchwartz hr (𝓕⁻ (liftWeight r g))) = g.toLp 2 volume := by
  apply Lp.ext
  have he := (included hr (𝓕⁻ (liftWeight r g))).spectrum_ae
  rw [lift_cancel] at he
  exact he.trans (g.coeFn_toLp _ _).symm

lemma approximate (hr : 0 ≤ r) (u : H^{-r}(E)) :
    ∃ f : ℕ → 𝓢(E,ℂ), Tendsto (fun n => includeSchwartz hr (f n)) atTop (𝓝 u) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (hd (spectrum (-r) u))
  choose f hf using hg
  refine ⟨fun n => 𝓕⁻ (liftWeight r (f n)),?_⟩
  have hh := ((spectrum (-r)).symm.continuous.tendsto _).comp ht
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  refine hh.congr fun n => ?_
  rw [comp_apply,←hf n,SchwartzMap.toLpCLM_apply,←spectrum_included hr,
    LinearIsometryEquiv.symm_apply_apply]

lemma included_mul (hr : 0 ≤ r) (φ : Cutoff E) (f : 𝓢(E,ℂ)) :
    (includeSchwartz hr (φ.times f)).toDistr = φ.multiply (includeSchwartz hr f).toDistr := by
  ext ψ
  rw [Cutoff.multiply_apply,←test_apply,←test_apply,(included hr _).eval,(included hr _).eval]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Cutoff.times_apply,smul_eq_mul,Complex.real_smul]
  ring

lemma included_dist (hr : 0 ≤ r) (φ : Cutoff E) (f g : 𝓢(E,ℂ)) :
    dist (includeSchwartz hr (φ.times f)) (includeSchwartz hr (φ.times g)) ≤
      size r φ * dist (includeSchwartz hr f) (includeSchwartz hr g) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply multiplier_norm hr φ (f:=f-g) ((included hr f).sub (included hr g))
  refine ((included hr _).sub (included hr _)).congr (ae_of_all _ fun x => ?_)
  simp [smul_sub]

end Multiplier
end NonlinearEW.Sobolev
