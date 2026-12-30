import NonlinearEW

open NonlinearEW
#print axioms White.Profile.flat_eq
#print axioms White.Profile.full_l1
#print axioms White.Profile.full_mean
#print axioms normalized_coupling
#print axioms tendsto_symbol
#print axioms gaussian_limit
#print axioms White.Data.affine_bound
#print axioms White.Data.affine_comparison
#print axioms Flat.Probe.field
#print axioms Flat.Probe.normalization
#print axioms Flat.Probe.kernel
#print axioms Flat.weak_iff
#print axioms Flat.joint_limit
#check Flat.joint_limit
#print axioms Stein.linear
#print axioms Flat.wasserstein_bound
#print axioms Flat.wasserstein_limit
#print axioms Flat.two_frequencies
#check Flat.wasserstein_limit
#print axioms exists_integral
#print axioms Joint.joint_of_comparison
#print axioms White.remove_high
#print axioms White.peak_bound
#print axioms compInt_uniform
#print axioms White.Profile.tested_remainder_eq
#print axioms White.Profile.tested_power
#print axioms White.Profile.step_ae
#print axioms White.Data.oneCost_limit

-- Finite families of signed tests in the main paper, Lemma 3.1.
#print axioms Joint.noise_limit
#check Joint.noise_limit
#print axioms symbol_formula
#print axioms symbol_integral
#print axioms White.centered_step
#print axioms Flat.comparison_small
#print axioms Flat.small_iff
#print axioms Flat.wasserstein_small
#check Flat.wasserstein_small
#print axioms Flat.wasserstein_power
#print axioms Flat.errorScale_limit
#check Flat.wasserstein_power
#print axioms White.Data.oneCost_eq
#print axioms Stein.compared
#print axioms perturbed_wasserstein_lower

-- The additional proofs and the connection between both libraries.
#print axioms Flat.joint_mild
#print axioms Transport.levy_to_white
#print axioms Transport.mild_daniell
#print axioms FlatCase.joint
#print axioms FlatCase.mild
#print axioms FlatCase.initial
#print axioms FlatCase.mass
#print axioms FlatCase.adapted
#print axioms FlatCase.nonnegative
#print axioms Configuration.mecke
#print axioms Canonical.W
#print axioms Canonical.heat_integral
#print axioms FlatCase.tested
#print axioms StrongSpace.joint_cutoff_white
#print axioms StrongSpace.joint_real
#print axioms StrongSpace.JointSample.real
#print axioms Band.nested_error
#print axioms Marked.compensated_power_four
#print axioms compInt_power_four
#print axioms Flat.cutlemma
#print axioms Flat.flat_mild
#print axioms Flat.point_estimate
#print axioms Flat.error_estimate
#print axioms Flat.variance_pos
#print axioms Flat.mild_weak_rate
#print axioms Flat.mild_small_rate
#print axioms Sobolev.local_noise_convergence
#print axioms StrongSpace.noise_distribution_limit
#print axioms StrongSpace.noise_cutoff_white
#print axioms StrongSpace.noise_real
#print axioms StrongSpace.NoiseSample.real
#print axioms Companion.main
#print axioms StrongSpace.spatial_limit
#print axioms StrongSpace.spatial_ew
#print axioms StrongSpace.LimitLaw.no_density
#print axioms Positive.joint_limit
#print axioms Positive.scalar_limit
#print axioms Threshold.joint_mild
#print axioms Threshold.scalar_mild
#print axioms Ordered.mild_point
#print axioms Ordered.point_lognormal
#print axioms Sobolev.Planar.local_mild_convergence
#print axioms Sobolev.Combined.joint_convergence
#print axioms Positive.sigma_formula
#print axioms FlatCase.main
#print axioms Canonical.spatial
#print axioms StrongSpace.distribution_driven
#print axioms StrongSpace.distribution_limit
#print axioms StrongSpace.distribution_measure_ext
#print axioms StrongSpace.joint_driven
#print axioms StrongSpace.spatial_cutoff_white
#print axioms StrongSpace.spatial_real
#print axioms StrongSpace.DistributionSample.real
#print axioms Companion.sharp
#print axioms Threshold.gaussian_iff
#print axioms Threshold.unmodified_iff
#print axioms Threshold.tightness
#print axioms Threshold.critical_escape
#print axioms Threshold.scale_necessary
#print axioms Ordered.subcritical_laws
#print axioms Cells.properties
#print axioms Concentration.small_ball
#print axioms Cells.small_ball
#print axioms Positive.strictMonoOn_sigma
#print axioms Sharp.sharp_upper_mild
#print axioms Sharp.Bias.uniform_rate
#print axioms Compensator.Point.escape_atTop
#print axioms Thinning.escape_of_laws
#print axioms FlatCase.sharp
#print axioms FlatCase.ew_iff
#print axioms Positive.coupling_gaussian_iff
#print axioms Positive.slope_threshold
#print axioms Positive.linear_example
#print axioms Positive.betaStar_eq
#print axioms Positive.linear_coupling
#print axioms FlatCase.signed_rate
#print axioms Sharp.eventual_upper
#print axioms Hilbert.exists_integrals_gaussian_limit
#print axioms Hilbert.joint_limit
#print axioms Hilbert.driven
#print axioms Hilbert.countable_driven
#print axioms StrongSpace.noise_driven
#print axioms Hilbert.half_space_limit
#print axioms Hilbert.half_space_single
#print axioms Hilbert.IsIntegral.normalization
#print axioms Positive.series
#print axioms Positive.polynomial_tails
#print axioms Positive.A_characterization
#print axioms Ordered.AdmissibleData.point_approx
#print axioms Ordered.AdmissibleData.spatial_approx
#print axioms Positive.region_eventually
#print axioms Ordered.admissible_of_region
#print axioms Ordered.Endpoint.of_initial
#print axioms Ordered.Endpoint.of_test
#print axioms Ordered.AdmissibleData.signed_point
#print axioms Ordered.AdmissibleData.signed_spatial
#print axioms Ordered.AdmissibleData.bridge_uniform
#print axioms Ordered.AdmissibleData.point_fixed
#print axioms Ordered.AdmissibleData.bridge_fixed
#print axioms Ordered.AdmissibleData.window_error
#print axioms Positive.bad_bound
#print axioms Ordered.proposition_power
#print axioms Ordered.bridge_prop
#print axioms Ordered.uniform_bridge_estimate
#print axioms Ordered.ExpData.relative_exp
#print axioms Ordered.ExpData.bridge_exp
#print axioms Ordered.ExpData.point_exp
#print axioms Ordered.ExpData.signed_point_exp
#print axioms Ordered.ExpData.signed_spatial_exp
#print axioms Ordered.uniform_bridge_power
#print axioms Ordered.PowerWindow.point_relative
#print axioms Ordered.PowerWindow.test_moment
#print axioms Ordered.approximant_exp_norm
#print axioms Positive.Moment.orderedL2_fourth
#print axioms Positive.tuned_variance
#print axioms Positive.tuned_fourth
#print axioms Positive.tuned_normal
#print axioms Positive.observed_normal
#print axioms Positive.spatial_normal
#print axioms Positive.normal_approximation
#print axioms Positive.Observations.Estimates
#print axioms Positive.Observations.S_close
#print axioms Positive.Observations.S_fourth
#print axioms Positive.Observations.S_distance
#print axioms Positive.Observations.X_distance
#print axioms Ordered.Approach.recovery
#print axioms Ordered.Approach.point_tests
#print axioms Ordered.flat_point
#print axioms Ordered.Rate.strongflat
#print axioms Ordered.Rate.strongflat_sequence
#print axioms Sharp.Expansion.characteristic_limit
#print axioms Sharp.Expansion.second_order
#print axioms Sharp.Expansion.tilted
#print axioms Sharp.Expansion.lost_one
#print axioms Sharp.Expansion.kept_energy
#print axioms Sharp.Expansion.fixed_estimate
#print axioms Sharp.Expansion.smooth_limit
#print axioms Sharp.Expansion.second_spec
#print axioms Sharp.Expansion.retained_variance
#print axioms Sharp.Expansion.second_moment
#print axioms Sharp.Expansion.second_fourth_limit
#print axioms Sharp.Expansion.retained_contraction
#print axioms Sharp.Expansion.absolute_contraction_square
#print axioms Sharp.Expansion.weightedMass_limit
#print axioms Sharp.Expansion.keptMass_limit
#print axioms Sharp.Correction.mixed_cap
#print axioms Sharp.Correction.one_limit
#print axioms Sharp.Correction.two_limit
#print axioms Sharp.Correction.capped_limit
#print axioms Sharp.Correction.transfer
#print axioms Sharp.Correction.nonlinear_limit
#print axioms Compensator.Point.score_bound
#print axioms Compensator.Point.score_power
#print axioms Compensator.Point.pointwise
#print axioms Sharp.Bias.sharp_mild
#print axioms Sharp.Bias.band_lower
#print axioms Sharp.Thin.dense_second
#print axioms Sharp.Bias.linear_lower
#print axioms Sharp.Bias.normalized_zero
#print axioms Compensator.balance
#print axioms Compensator.escape
#print axioms Cells.full_mix
#print axioms Cells.logCDF
#print axioms FlatCase.frequency_expansion
#print axioms FlatCase.frequency_lower
#print axioms Sharp.Correction.linear_real
#print axioms Sharp.Correction.real_expansion
#print axioms Sharp.Correction.frequency_lower
#print axioms Sharp.Correction.lower_bound
#print axioms FlatCase.joint_positive
#print axioms FlatCase.joint_tested
#print axioms FlatCase.extra_noise_pos
#print axioms Coupled.independent
#print axioms Coupled.output_law
#print axioms Coupled.projected_law
#print axioms CoupledFirst.l1_bound
#print axioms CoupledLaw.project
#print axioms CoupledLaw.vector_all
#print axioms Coupled.space_limit
#print axioms Coupled.noise_cutoff
#print axioms Coupled.output_cutoff
#print axioms Coupled.mixed_real
#print axioms Transport.daniell_stable
#print axioms Transport.raw_isIntegral
#print axioms Transport.compensated_eq
#print axioms Transport.input_pair
#print axioms Transport.white_joint_law
#print axioms Flat.joint_noise_mild
#print axioms Positive.tendsto_sigma_critical
#print axioms Positive.tendsto_sigma_zero
#print axioms Compensator.Root.weight_le
#print axioms Compensator.Root.past_le
#print axioms Compensator.Point.collapse_atTop
#print axioms Thinning.collapse_of_laws
#print axioms Thinning.score_mono
#print axioms Sharp.witness_energy
#print axioms Sharp.tangent_uniform
#check FlatCase.joint_positive
#check FlatCase.joint_tested
#check CoupledLaw.vector_all
#check Coupled.output_cutoff
#check FlatCase.frequency_expansion
#check FlatCase.frequency_lower
#check FlatCase.signed_rate
#check Sharp.Correction.nonlinear_limit
#check Sharp.Expansion.retained_variance
#check Sharp.Expansion.retained_contraction
#check Sharp.Expansion.absolute_contraction_square
#check Sharp.Expansion.second_fourth_limit
#check StrongSpace.spatial_cutoff_white
#check Hilbert.IsIntegral.normalization
#check FlatCase.mild
#check FlatCase.mass
#check FlatCase.joint
#check FlatCase.tested
#check FlatCase.main
#check FlatCase.sharp
#check FlatCase.ew_iff
#check Positive.spatial_normal
#check Ordered.Rate.strongflat
#check Companion.main
#check Companion.sharp
#check Threshold.joint_mild
#check Threshold.gaussian_iff
#check Ordered.mild_point
#check StrongSpace.spatial_ew
#check Sharp.Expansion.second_order
#check Flat.flat_mild
#check Transport.mild_daniell
#check Transport.levy_to_white
#check Sobolev.Combined.joint_convergence
#check Positive.series
#check Cells.properties
#check Concentration.small_ball
#check Cells.small_ball
#check Sharp.sharp_upper_mild
#check Sharp.Bias.uniform_rate
#check Ordered.bridge_prop
#check Ordered.uniform_bridge_estimate
#check Ordered.uniform_bridge_power
#check Compensator.Point.score_power
#check Compensator.Point.escape_atTop
#check Thinning.escape_of_laws

-- Keep the declaration names and their defining modules together. The coverage
-- index is checked against these full names, including their namespaces.
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let marker := "#print axioms "
  for line in (← getFileMap).source.splitOn "\n" do
    if line.startsWith marker then
      let shortName := (line.drop marker.length).toString.trimAscii.toString
      let name := ("NonlinearEW." ++ shortName).toName
      let some mod ← findModuleOf? name | throwError "Missing module for {name}"
      IO.println s!"SOURCE {name} {mod}"

-- The threshold in both bridge estimates must be uniform in the Poisson
-- realization. Check the types even if a declaration is later restated.
open MeasureTheory ProbabilityTheory StablePAM Set Filter
open scoped ENNReal Topology
open NonlinearEW.Positive (critical)
namespace NonlinearEW.Ordered
variable {G ρ T v r : ℝ}

example (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hr : 1 < r) (hr' : r < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N],
      SatisfiesMecke N P (intensity 2 α) →
      ∀ (s : ℝ) (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)), s < q.1 → q.1-s ≤ T →
        (∫⁻ ω, ‖ratio N α β s y q ω‖ₑ ^ r ∂P) ≤ ENNReal.ofReal (uniformMoment G ρ T) :=
  uniform_bridge_power hG hρ hT hm hr hr'

example (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hp : 1 < v) (hp' : v < 2) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
      α*β^α = κ*τ^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
        (hN : SatisfiesMecke N P (intensity 2 α)),
      ∀ t, 0 < t → t ≤ T → ∀ x y,
        eLpNorm (ratio N α β 0 y (t,x)) (ENNReal.ofReal v) P ≤
          ENNReal.ofReal ((uniformMoment G ρ T) ^ (1/v)) ∧
        ∃ h : AdmissibleData α β (physicalCap α β ρ) t T κ G,
          eLpNorm (ratio N α β 0 y (t,x) - h.bridge hN x y) (ENNReal.ofReal v) P ≤
            expBound G ρ T α v (startOrder v) 1 (bridgeVariance G ρ T) :=
  bridge_prop hG hρ hT hm hp hp'

-- Check the assertion with the constants outside the limit and the
-- deterministic approximation before every choice of noise and endpoints.
example {G ρ T p : ℝ} (hG : 0 < G) (hρ : 0 < ρ) (hT : 0 < T)
    (hm : G * Real.exp ρ < critical) (hp : 1 < p) (hp' : p < 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ α β κ : ℝ, 2-α = τ → 0 < κ → κ ≤ G → 0 < β →
        α*β^α = κ*τ^2 →
        ∀ t : ℝ, 0 < t → t ≤ T →
        ∃ A : AdmissibleData α β (physicalCap α β ρ) t T κ G,
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {N : Kernel Ω (Atom (Fin 2 → ℝ))} [IsSFiniteKernel N]
          (hN : SatisfiesMecke N P (intensity 2 α)), ∀ x y : Fin 2 → ℝ,
          eLpNorm (ratio N α β 0 y (t,x)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
          eLpNorm (ratio N α β 0 y (t,x) - A.bridge hN x y) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (C * Real.exp (-c/τ)) :=
  uniform_bridge_estimate hG hρ hT hm hp hp'

-- The intensity and scaling hypotheses have witnesses at every index in
-- the punctured interval. In particular no common noise is assumed.
example {τ κ : ℝ} (ht : τ ∈ Ioo (0:ℝ) 1) (hk : 0 < κ) :
    ∃ α β : ℝ, 1 < α ∧ α < 2 ∧ 2-α = τ ∧ 0 < β ∧ α*β^α = κ*τ^2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Kernel Ω (Atom (Fin 2 → ℝ))),
        IsProbabilityMeasure P ∧ IsSFiniteKernel N ∧ SatisfiesMecke N P (intensity 2 α) := by
  have ha : 0 < 2 - τ := by linarith [ht.2]
  have ht0 := ht.1
  refine ⟨2-τ, (κ*τ^2/(2-τ))^((2-τ)⁻¹), by linarith [ht.2], by linarith,
    sub_sub_cancel _ _, by positivity, ?_, StablePAM.exists_poisson 2 (2-τ)⟩
  rw [Real.rpow_inv_rpow (by positivity) ha.ne', mul_div_cancel₀ _ ha.ne']

-- Both estimates must apply on the same law at each index. Choose one
-- threshold for all 0 < κ ≤ G. Exhibit the coefficient and a Poisson law
-- and apply the uniform statements for every admissible time and endpoint.
example {G T p : ℝ} (hG : G ∈ Ioo 0 critical) (hT : 0 < T)
    (hp : 1 < p) (hp' : p < 2) :
    ∃ ρ C c δ : ℝ, 0 < ρ ∧ G * Real.exp ρ < critical ∧ 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ τ ∈ Ioo (0:ℝ) δ, ∀ κ ∈ Ioc (0:ℝ) G,
      let α := 2-τ
      let β := (κ*τ^2/α)^(α⁻¹)
      1 < α ∧ α < 2 ∧ 0 < β ∧ α*β^α = κ*τ^2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (N : Kernel Ω (Atom (Fin 2 → ℝ))) (_ : IsProbabilityMeasure P)
        (_ : IsSFiniteKernel N) (hN : SatisfiesMecke N P (intensity 2 α)),
        (∀ (s : ℝ) (y : Fin 2 → ℝ) (q : ℝ × (Fin 2 → ℝ)), s < q.1 → q.1-s ≤ T →
          (∫⁻ ω, ‖ratio N α β s y q ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (uniformMoment G ρ T)) ∧
        ∀ t ∈ Ioc (0:ℝ) T, ∃ A : AdmissibleData α β (physicalCap α β ρ) t T κ G,
          ∀ x y : Fin 2 → ℝ,
            eLpNorm (ratio N α β 0 y (t,x)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
            eLpNorm (ratio N α β 0 y (t,x) - A.bridge hN x y) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * Real.exp (-c/τ)) := by
  obtain ⟨ρ,hρ,hm⟩ := NonlinearEW.Positive.choose_slack hG
  obtain ⟨C,c,hC,hc,hw⟩ := uniform_bridge_estimate.{0} hG.1 hρ hT hm hp hp'
  have hh := uniform_bridge_power.{0} hG.1 hρ hT hm hp hp'
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hw.and hh).and (eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))))
  refine ⟨ρ,C,c,δ,hρ,hm,hC,hc,hδ,?_⟩
  intro τ hτ κ hk α β
  obtain ⟨⟨ha,hb⟩,ht⟩ := hs hτ
  have ht' : τ ∈ Ioo (0:ℝ) 1 := ht
  have ht₀ := ht'.1
  have hκ := hk.1
  have ha₁ : 1 < α := by dsimp [α]; linarith [ht'.2]
  have ha₂ : α < 2 := by dsimp [α]; linarith
  have ha₀ : 0 < α := by linarith
  have hβ : 0 < β := by unfold β; positivity
  have he : α*β^α = κ*τ^2 := by
    unfold β
    rw [Real.rpow_inv_rpow (by positivity) ha₀.ne', mul_div_cancel₀ _ ha₀.ne']
  obtain ⟨Ω,m,P,N,hP,hN,hM⟩ := StablePAM.exists_poisson 2 α
  refine ⟨ha₁,ha₂,hβ,he,Ω,m,P,N,hP,hN,hM,
    hb α β κ (sub_sub_cancel _ _) hk.1 hk.2 hβ he hM,?_⟩
  intro t ht
  obtain ⟨A,hA⟩ := ha α β κ (sub_sub_cancel _ _) hk.1 hk.2 hβ he t ht.1 ht.2
  exact ⟨A,hA hM⟩

end NonlinearEW.Ordered
