import NonlinearEW.SobolevSpectrum

/-!
# Parameter measurability of negative Sobolev representatives

Jointly measurable Fourier coordinates give measurable Hilbert-space
observations. We work with the completed Sobolev norm and do not need
the representative functions to be continuous in the parameter.
-/
open MeasureTheory ProbabilityTheory StablePAM Set Function Filter FourierTransform TemperedDistribution
open scoped ENNReal NNReal Topology RealInnerProductSpace SchwartzMap BesselPotentialSpace
noncomputable section
namespace NonlinearEW.Sobolev

variable {A : Type*} [MeasurableSpace A]

lemma measurable_of_dist {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {f : A → H}
    (h : ∀ v, Measurable (fun a => dist (f a) v)) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  choose ε hε hε' using fun v : U => Metric.isOpen_iff.mp hU v.val v.property
  let B := fun v : U => Metric.ball v.val (ε v)
  have hc : U ⊆ ⋃ v, B v := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball_self (hε ⟨v,hv⟩)⟩
  obtain ⟨J,hJ,hcover⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    B (fun _ => Metric.isOpen_ball) hc
  have he : U = ⋃ j ∈ J, B j :=
    Subset.antisymm hcover (iUnion₂_subset fun j _ => hε' j)
  rw [he,preimage_iUnion₂]
  exact MeasurableSet.biUnion hJ (fun j _ => measurableSet_lt (h j.val) measurable_const)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {r s : ℝ}

lemma measurable_of_spectrum {g : A → E → ℂ} {X : A → H^{s}(E)}
    (hg : Measurable (uncurry g)) (he : ∀ a, ⇑(spectrum s (X a)) =ᵐ[volume] g a) :
    Measurable X := by
  apply measurable_of_dist
  intro v
  let y := spectrum s v
  have hm : Measurable (fun p : A × E => ‖g p.1 p.2 - y p.2‖^2) :=
    (hg.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)).norm.pow_const 2
  have hi : Measurable (fun a => ∫ z, ‖g a z - y z‖^2) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hd (a) : dist (X a) v = Real.sqrt (∫ z, ‖g a z - y z‖^2) := by
    rw [dist_eq_norm,← (spectrum s).norm_map, map_sub]
    change ‖spectrum s (X a) - y‖ = _
    have hx := norm_sq_L2 (spectrum s (X a) - y)
    have h' : (∫ z, ‖(spectrum s (X a) - y) z‖^2) = ∫ z, ‖g a z - y z‖^2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (spectrum s (X a)) y, he a] with z hz hz'
      rw [hz,Pi.sub_apply,hz']
    rw [← h',← hx,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hd]
  exact Real.continuous_sqrt.measurable.comp hi

lemma measurable_fft {f : A → E → ℂ} (hm : Measurable (uncurry f)) :
    Measurable (fun p : A × E => 𝓕 (f p.1) p.2) := by
  have hf : Measurable (fun p : (A × E) × E =>
      Complex.exp ((↑(-2 * Real.pi * ⟪p.2,p.1.2⟫) * Complex.I)) • f p.1.1 p.2) :=
    Measurable.smul (show Measurable (fun p : (A × E) × E =>
      Complex.exp ((↑(-2 * Real.pi * ⟪p.2,p.1.2⟫) * Complex.I))) by fun_prop)
      (hm.comp (measurable_fst.fst.prodMk measurable_snd))
  simp_rw [Real.fourier_eq']
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_weighted {f : A → E → ℂ} (hm : Measurable (uncurry f)) (r : ℝ) :
    Measurable (fun p : A × E => weighted r (f p.1) p.2) :=
  (Measurable.pow_const (measurable_const.add (measurable_snd.norm.pow_const 2)) _).smul
    (measurable_fft hm)

lemma measurable_represent {f : A → E → ℂ} (hm : Measurable (uncurry f))
    (hi : ∀ a, Integrable (f a)) (h₂ : ∀ a, MemLp (weighted r (f a)) 2 volume) :
    Measurable (fun a => represent (hi a) (h₂ a)) := by
  apply measurable_of_spectrum (g := fun a => weighted r (f a)) (measurable_weighted hm _)
  intro a
  rw [represent_spectrum]
  exact (h₂ a).coeFn_toLp

end NonlinearEW.Sobolev
