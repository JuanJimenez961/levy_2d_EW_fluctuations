# Lean 4 proofs for the flat case

Start with [FlatCase](NonlinearEW/FlatCase.lean) and [FlatCaseThreshold](NonlinearEW/FlatCaseThreshold.lean). Names below omit the prefix `NonlinearEW`.

| Declaration | Conclusion |
| --- | --- |
| [FlatCase.mild](NonlinearEW/FlatCaseSolution.lean) | Predictable mild solution, with its integral in the Daniell domain. `initial` and `mass` give the initial condition and mean one. |
| [FlatCase.joint](NonlinearEW/FlatCaseThreshold.lean) | Joint convergence of the noise and the solution fluctuations at vanishing $\beta_\alpha/(2-\alpha)$. |
| [FlatCase.joint_tested](NonlinearEW/FlatCaseCoupled.lean) | Joint convergence of normalized stable noise integrals and tested mild solutions for $0\le g<g_*$. |
| [FlatCase.joint_positive](NonlinearEW/FlatCaseCoupled.lean) | Same coupling range in the product of the local negative Sobolev spaces, including any countable family of fixed positive times. |
| [FlatCase.tested](NonlinearEW/FlatCase.lean) | Finite families of bounded integrable Borel tests at positive times, allowing signs and singular covariance. |
| [FlatCase.main](NonlinearEW/FlatCase.lean) | Spatial convergence and the separate single-point law for $0\le g<g_*$. |
| [FlatCase.ew_iff](NonlinearEW/FlatCase.lean) | Characterization of the coupling by one nonnegative test of positive integral. The condition is $\beta_\alpha/(2-\alpha)\to\sqrt{g/2}$. |
| [FlatCase.sharp](NonlinearEW/FlatCaseThreshold.lean) | Tightness, escape, the converse at zero and the sharp first Wasserstein estimate for nonnegative tests of positive integral. |
| [FlatCase.frequency_expansion](NonlinearEW/FlatCaseFrequency.lean) | First-order expansion of the real part of the characteristic function for $g_\alpha\to0$. |
| [FlatCase.signed_rate](NonlinearEW/FlatCaseFrequency.lean) | Sharp order $\tau+g_\alpha$ for any bounded integrable test with $\lVert h\rVert_2>0$. |

## What the theorems take as input

All statements use arbitrary sequences $1<\alpha_n<2$ tending to two and positive couplings. The assumption on the coupling depends on the theorem. The distribution-valued limits allow countable lists of positive times and tests. Each `Flat.Probe` specifies its own time and a bounded integrable Borel function. The sharp converse and tightness criterion require a nonnegative test with positive integral. The tightness and escape conclusions also require $a_\alpha\to0$.

[Configuration.mecke](NonlinearEW/ConfigComplete.lean) constructs the Poisson input on the completion of a configuration space. [Canonical.W](NonlinearEW/IsoWhite.lean) constructs the Gaussian family from a Hilbert basis and independent standard normals. Neither space is an extra hypothesis of `FlatCase.main`. [Flat.joint_limit](NonlinearEW/Flat.lean) and [Companion](NonlinearEW/Companion.lean) allow arbitrary input spaces with an s-finite kernel satisfying the same Mecke identity. Tests and the solution use positive times.

## Correspondence with the paper

The following names are relative to `NonlinearEW`.

| Object or step | Lean source |
| --- | --- |
| Stable symbol and Gaussian convergence | [Symbol](NonlinearEW/Symbol.lean), [GaussianLimit](NonlinearEW/GaussianLimit.lean) |
| Positive cutoff series and measurable limit | [Profile](NonlinearEW/Profile.lean), [PAMLimit](NonlinearEW/PAMLimit.lean) |
| Large jumps, uniform Poisson estimate and bounded-band moments | [PAMLarge](NonlinearEW/PAMLarge.lean), [UniformPoisson](NonlinearEW/UniformPoisson.lean), [PAMMoment](NonlinearEW/PAMMoment.lean) |
| Testing and the nonlinear remainder | [TestedFubini](NonlinearEW/TestedFubini.lean), [TestedBand](NonlinearEW/TestedBand.lean), [TestedTop](NonlinearEW/TestedTop.lean) |
| Comparison with the stable linear term | [LinearObservation](NonlinearEW/LinearObservation.lean), [LinearRate](NonlinearEW/LinearRate.lean), [LinearPAM](NonlinearEW/LinearPAM.lean) |
| Covariance and joint law | [Gram](NonlinearEW/Gram.lean), [JointLaw](NonlinearEW/JointLaw.lean) |
| Specialization to constant initial data and identity observable | [Flat](NonlinearEW/Flat.lean) |

`White.Profile.full` uses the liminf along cutoffs $1/(k+1)$. The lemmas `step_ae` and `full_l1` prove convergence. The lemma `White.Profile.flat_eq` identifies this version almost surely at each fixed point with the library's `solLimit`. The formal statement uses the jointly measurable version under the spatial integral.

`Flat.Probe.field` reduces the signed profile decomposition to the flat field. `Flat.Probe.normalization` identifies the centered spatial integral divided by the scale in the paper. `Flat.Probe.kernel` gives the backward heat test. The limit is the multivariate Gaussian with the Gram matrix of these tests, including the case of singular covariance.

[CutoffLemma](NonlinearEW/CutoffLemma.lean) proves the uniform cutoff estimates for a fixed upper level and for the full field. [MildBridge](NonlinearEW/MildBridge.lean) identifies the measurable limit with a predictable solution at deterministic points and after spatial testing. The uniqueness of a limit in measure is distinct from uniqueness among arbitrary solutions of an SPDE.

## Lévy and Gaussian integration

1. [StableBasis](NonlinearEW/StableBasis.lean) uses the positive-time part of the Mecke kernel. The Lévy basis is defined on a complete probability space. The drift $-\alpha/(\alpha-1)$ compensates the jumps above one.
2. [StableDomain](NonlinearEW/StableDomain.lean) proves that a predictable integrand belongs to the Daniell domain exactly when its pathwise $\alpha$-power integral is finite. [StableRaw](NonlinearEW/StableRaw.lean) identifies the integral as the compensated cutoff limit. [SamePoisson](NonlinearEW/SamePoisson.lean) compares the integral conventions.
3. [PAMIntegral](NonlinearEW/PAMIntegral.lean) applies this construction to the predictable solution. The dimension condition is $d(\alpha-1)<2$. Each identity holds almost surely at the specified deterministic point.
4. [EWWithBasis](NonlinearEW/EWWithBasis.lean) and [SobolevJoint](NonlinearEW/SobolevJoint.lean) use the same Gaussian integral for all limiting coordinates. The former treats finite tests, the latter also gives local convergence of distributions. The limiting Gaussian law is specified by the deterministic covariance. Its realization on a particular filtered space takes an isonormal family as input. See [Gaussian source provenance](NonlinearEW/Source/README.md).

## Analytic companion

Start with [Companion](NonlinearEW/Companion.lean). Both final declarations take a sequence of Poisson kernels with the Mecke property, positive couplings and indices in $(1,2)$ tending to two. The underlying probability space can vary across the sequence.

- **Companion.main** combines [StrongSpace.spatial_limit](NonlinearEW/StrongSpaceMain.lean) and [Ordered.mild_point](NonlinearEW/OrderedMildPoint.lean) for $0\le g<g_*$. The first conclusion includes convergence in distribution in the local Sobolev model jointly with spatial probes. The second gives a one-point law of the original solution. It implies no joint law between the point and the field.
- **Companion.sharp** assumes $h\ge0$ and $\int h>0$. It gives the tightness criterion, escape from bounded intervals, the converse for convergence to the unmodified EW law and the sharp order of the first Wasserstein distance. The vanishing scale hypothesis appears only in the tightness and escape conclusions. [ThresholdTheorem](NonlinearEW/ThresholdTheorem.lean) proves the converse for each subcritical Gaussian coefficient. The rate for general signed tests with $\|h\|_2>0$ is [FlatCase.signed_rate](NonlinearEW/FlatCaseFrequency.lean).
- [ExpansionCharacteristic](NonlinearEW/ExpansionCharacteristic.lean) gives the mixed characteristic function expansion for a fixed upper level. The rate in [BiasRate](NonlinearEW/BiasRate.lean) uses the independent convex test argument.

### The joint law in Theorem 1.3

- [CoupledFirst](NonlinearEW/CoupledFirst.lean) and [CoupledFirstBound](NonlinearEW/CoupledFirstBound.lean) approximate a signed input on the same Poisson space as the solution. [CoupledBlockVariance](NonlinearEW/CoupledBlockVariance.lean) computes the mixed variance.
- [CoupledProjection](NonlinearEW/CoupledProjection.lean) treats one linear combination of the input and the output. [CoupledVector](NonlinearEW/CoupledVector.lean) proves the joint law for every finite vector, including singular covariances.
- [CoupledWhite](NonlinearEW/CoupledWhite.lean) realizes the limit on two independent copies of the canonical white-noise space. The coefficient of the first heat response is one. The coefficient of the independent heat response is $\sqrt{\sigma_g^2-1}$.
- [CoupledSpace](NonlinearEW/CoupledSpace.lean) uses finite-dimensional convergence to identify the joint limit in local Sobolev spaces. [FlatCaseCoupled](NonlinearEW/FlatCaseCoupled.lean) proves its finite-dimensional hypothesis from the assumptions of the paper. [CoupledSpaceCutoff](NonlinearEW/CoupledSpaceCutoff.lean) gives the Hilbert integrals for every smooth localization.

### The two uniform estimates

[Positive.spatial_normal](NonlinearEW/PositiveSpatialNormal.lean) proves the four estimates of Lemma 5.1 with signed end functions and varying time intervals. [Observations.Estimates](NonlinearEW/PositiveObservationResult.lean) specifies the centered sum and the bounds on its second and fourth moments and the two first Wasserstein distances. [Ordered.Rate.strongflat](NonlinearEW/OrderedStrongFlat.lean) proves Lemma 6.1 at $(1,0)$ uniformly for $c\tau^D\le g_\alpha\le\bar g<g_*$. The unscaled one-point limit at any fixed positive time follows separately.

[StrongSpace.distribution_driven](NonlinearEW/StrongSpaceDriven.lean) represents the limiting distribution by its action on tests on the Gaussian space. [StrongSpace.distribution_measure_ext](NonlinearEW/StrongSpaceUnique.lean) shows that these joint tests determine its law.

[HilbertNormalization](NonlinearEW/HilbertNormalization.lean) relates the scaled stochastic integral to the integral of the scaled kernel. [HilbertHalfSpace](NonlinearEW/HilbertHalfSpace.lean) uses kernels on positive time. [StrongSpaceCutoffWhite](NonlinearEW/StrongSpaceCutoffWhite.lean) identifies localized transforms with white noise integrals. [StrongSpaceReality](NonlinearEW/StrongSpaceReality.lean) checks reality of the fields represented by their Fourier coordinates.

### Ingredients

- [HilbertLimit](NonlinearEW/HilbertLimit.lean), [HilbertJoint](NonlinearEW/HilbertJoint.lean) and [SobolevWhite](NonlinearEW/SobolevWhite.lean) treat Hilbert-valued stochastic integrals and local Gaussian white noise.
- [SobolevEW](NonlinearEW/SobolevEW.lean) gives the fixed-time negative Sobolev limit for the weak-coupling solution. The local topology is represented using compatible restrictions and weighted Fourier norms.
- [PositiveTails](NonlinearEW/PositiveTails.lean) sums the configuration series. [PositiveConstants](NonlinearEW/PositiveConstants.lean) proves the inverse exponential integral formula and monotonicity. The series determines the coefficient in [PositiveLimit](NonlinearEW/PositiveLimit.lean).
- [OrderedApprox](NonlinearEW/OrderedApprox.lean) treats the restricted ordered integrals. [PositiveBadBound](NonlinearEW/PositiveBadBound.lean) estimates the discarded configurations.
- [PAMConcentration](NonlinearEW/PAMConcentration.lean) gives log-concavity and the small-interval estimate. [JumpMoments](NonlinearEW/JumpMoments.lean) uses the pre-jump functional in a compensated change-of-variables formula.
- [PointFatou](NonlinearEW/PointFatou.lean) and [PointPower](NonlinearEW/PointPower.lean) give the uniform point estimate. [PointCollapse](NonlinearEW/PointCollapse.lean) permits moving observation times and points. [PastCollapse](NonlinearEW/PastCollapse.lean) transfers the vanishing clipped first moment to escape of the normalized spatial average.
- [ThinMonotone](NonlinearEW/ThinMonotone.lean) gives monotonicity in the coupling. [ThinEscape](NonlinearEW/ThinEscape.lean) uses the fixed subcritical point laws proved in [OrderedSubcritical](NonlinearEW/OrderedSubcritical.lean).
- [OrderedUniform](NonlinearEW/OrderedUniform.lean), [OrderedWindow](NonlinearEW/OrderedWindow.lean), [OrderedUniformPower](NonlinearEW/OrderedUniformPower.lean) and [PositiveFourthLimit](NonlinearEW/PositiveFourthLimit.lean) give the restricted moment estimates. [SharpUpper](NonlinearEW/SharpUpper.lean) gives the weak-coupling Wasserstein upper bound. [BiasRate](NonlinearEW/BiasRate.lean) proves both bounds with uniform constants when $\int h>0$. [OrderedPropPower](NonlinearEW/OrderedPropPower.lean) collects the bridge and interpolation estimates.

In [companion Proposition 4.3](../manuscript/companion.pdf#page=16) the stable index varies. In `Ordered.uniform_bridge_power` and `Ordered.bridge_prop`, the probability space, law and Poisson kernel are quantified after $\tau=2-\alpha$. The stronger statement `Ordered.uniform_bridge_estimate` chooses $C,c>0$ before the limit. For each admissible choice of the parameters and duration, a single approximation then works for every realization of the prescribed noise and both spatial endpoints. Lean writes $\kappa$ for the parameter $\lambda$ of Section 4 and $\rho$ for $b_0$.

## First Wasserstein distance

[FlatRates](NonlinearEW/FlatRates.lean) contains the solution comparison and its limit. The assumptions are those of the scalar version of the weak theorem with a positive variance for the heat test. [HeatVariance](NonlinearEW/HeatVariance.lean) discharges this hypothesis for every nonzero $L^2$ test in the stated class.

- [LinearWasserstein](NonlinearEW/LinearWasserstein.lean) proves Stein.linear, the two-sided order $2-\alpha$ for bounded integrable kernels of positive variance. The joint limit for $L^1\cap L^2$ kernels in [Joint.noise_limit](NonlinearEW/JointLaw.lean) requires no pointwise bound. [LowerBound](NonlinearEW/LowerBound.lean) uses the characteristic function at two frequencies.
- Flat.wasserstein_bound combines Stein.compared with White.Data.affine_bound at finite parameters. Flat.wasserstein_limit proves that the resulting distance tends to zero.
- [FlatPower](NonlinearEW/FlatPower.lean) proves Flat.wasserstein_power under $g_\alpha\to0$. Flat.errorScale_limit shows that the upper bound tends to zero. The formal bound has the same powers of the coupling and $2-\alpha$ as Proposition 4.1.
- [FlatSmall](NonlinearEW/FlatSmall.lean) proves Flat.small_iff, Flat.comparison_small and Flat.wasserstein_small. For $\beta_\alpha=o((2-\alpha)^2)$ the comparison cost divided by $2-\alpha$ tends to zero. The lower bound follows by applying perturbed_wasserstein_lower to the tested solution. This gives the two-sided estimate of Corollary 4.2.
- [FlatCase.frequency_expansion](NonlinearEW/FlatCaseFrequency.lean) proves the first-order expansion for the untruncated mild solution at each fixed positive frequency. [CorrectionNonlinear](NonlinearEW/CorrectionNonlinear.lean) identifies the term in $g_\alpha$. [CorrectionLinear](NonlinearEW/CorrectionLinear.lean) computes the term in $\tau$. [FlatCase.frequency_lower](NonlinearEW/FlatCaseFrequency.lean) uses both frequencies in (8.10) and proves the lower bound. [FlatCase.signed_rate](NonlinearEW/FlatCaseFrequency.lean) combines this with the upper estimate for $\|h\|_2>0$.
- [CorrectionEnergyRvar](NonlinearEW/CorrectionEnergyRvar.lean), [CorrectionEnergyFourth](NonlinearEW/CorrectionEnergyFourth.lean) and [CorrectionEnergyContraction](NonlinearEW/CorrectionEnergyContraction.lean) give the retained second moment, the fourth moment estimate and the contraction bounds. In `Sharp.Expansion.absolute_contraction_square`, the absolute value is inside the integral. This proves the bound on $\int D_M^2\,d\eta_M$ in (8.8). [CorrectionCap](NonlinearEW/CorrectionCap.lean) removes the lower cutoff in the mixed expectations. [CorrectionTailLimit](NonlinearEW/CorrectionTailLimit.lean) removes the upper one.

The formalization uses the [StablePAM library described in Jiménez and Mian](https://arxiv.org/pdf/2612.19663v1#page=53) for the underlying Poisson framework, cutoff solution and Wasserstein distance. The latter uses an infimum over couplings. The manuscripts use the equivalent Lipschitz formulation on the real line. The companion's Section 2 gives the quantile argument.

## Verification

Run the commands in the [root guide](../README.md). [Audit](Audit.lean) prints the statements of selected theorems and lists the axioms and defining modules of the named declarations. It also checks the three bridge statements against their intended types and constructs admissible parameters and noise for each $0<\tau<1$ and $\kappa>0$. Its last example applies the moment and error bounds to the same law at each index, with one threshold for all $0<\kappa\le G$. The finite-family noise limit is a theorem of the imported library. [AllAxioms](AllAxioms.lean) checks the axioms of every distinct project declaration, including private theorems. It reports the per-module entries and the counts of distinct names separately. The [proof index](../verification/COVERAGE.md) links the manuscript statements to their declarations.
