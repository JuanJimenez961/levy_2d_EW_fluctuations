# Research log for v0.1

This snapshot covers the planar white-noise equation with initial condition one and the identity observable. The input is stable for every index below two. The Gaussian equation in the conclusion is additive. The construction does not solve the pointwise multiplicative equation at index two.

## Proof map

| Status | Claim | Argument and location |
| --- | --- | --- |
| Lean checked | Equivalence of the two weak-coupling assumptions | Flat.weak_iff. This is an algebraic equivalence. Threshold.unmodified_iff proves necessity for nonnegative tests of positive integral. |
| Lean checked | Joint convergence of tested cutoff limits in weak coupling | Main Theorem 1.1, Flat.joint_limit. Finite vectors may have singular covariance. |
| Lean checked | Two-sided order $2-\alpha$ for the normalized stable integral of a bounded integrable kernel of positive variance | Main Proposition 4.1, Stein.linear. See the [counterexample for unbounded kernels](REVIEW.md#why-the-kernel-bound-matters). |
| Lean checked | Upper comparison bound and first Wasserstein convergence of the full tested cutoff limit | Flat.wasserstein_bound and Flat.wasserstein_limit. Flat.wasserstein_power gives the powers in Main Proposition 4.1. Flat.errorScale_limit proves that its upper bound vanishes. |
| Lean checked | Identification with the mild solution | Flat.flat_mild and Transport.mild_daniell. The Daniell formulation uses a complete probability space. |
| Lean checked | Joint convergence of the normalized noise and solution in local Sobolev spaces for $g_\alpha\to0$ | Sobolev.Combined.joint_limit gives the law. Sobolev.Combined.joint_convergence identifies the same Gaussian integral in all coordinates. |
| Lean checked | Configuration series and deterministic coefficient | Positive.series, Positive.A_characterization and Positive.sigma_formula. |
| Lean checked | Violating subsets and concentration | Positive.bad_bound and Cells.small_ball. These bounds alone do not imply convergence at positive coupling. |
| Lean checked | Two-sided order $2-\alpha$ for the full solution when $\beta_\alpha=o((2-\alpha)^2)$ | Main Corollary 4.2, Flat.small_iff, Flat.comparison_small and Flat.wasserstein_small. Flat.variance_pos proves positive heat variance for $\lVert h\rVert_2>0$. In this range the comparison error is little-o of the linear noise error. |
| Lean checked | Identification of $\sigma_g$ in the Gaussian EW law for $0\le g<g_*$ | Positive.scalar_limit and Positive.joint_limit. The predictable mild version follows by ThresholdSpatial. |
| Lean checked | Pointwise lognormal law | Ordered.point_lognormal and Ordered.mild_point give the one-point law at every fixed positive time and location. |
| Lean checked | Spatial convergence at positive and zero limiting coupling | StrongSpace.spatial_limit proves convergence jointly with tests. Companion.main also records almost sure failure of local square integrability. |
| Lean checked | Uniform spatial approximation in Lemma 5.1 | Positive.spatial_normal and Positive.normal_approximation. The estimate allows varying intervals and signed end functions. Lean fixes the cutoff by Positive.minimumCap. |
| Lean checked | One-point estimate in Lemma 6.1 | Ordered.Rate.strongflat gives the Wasserstein bound $C\sqrt{g_\alpha\tau(1+\log(1/\tau))}$ at $(1,0)$ for $c\tau^D\le g_\alpha\le\bar g<g_*$. |
| Lean checked | Poisson measure and stable equation | Configuration.mecke and FlatCase.mild construct the noise and identify the predictable solution. |
| Lean checked | Realization on a Gaussian space | Canonical.W constructs the filtered Gaussian family. FlatCase.joint proves joint convergence with the noise for $g_\alpha\to0$. FlatCase.main gives the spatial and one-point limits for $0\le g<g_*$. |
| Lean checked | Joint input and output law for $0\le g<g_*$ | Companion Theorem 1.3. FlatCase.joint_tested and FlatCase.joint_positive construct both sides. The additional independent white noise has coefficient $\sqrt{\sigma_g^2-1}$. |
| Lean checked | Identification by a single test | FlatCase.ew_iff shows that $\beta_\alpha/(2-\alpha)\to\sqrt{g/2}$ is necessary and sufficient for the EW law with coefficient $\sigma_g$, for a nonnegative test of positive integral. |
| Lean checked | Quantitative pointwise collapse | Companion Proposition 8.2, Compensator.Point.score_power and Compensator.Point.pointwise, with arbitrary moving time and location when $t_\alpha^\tau g_\alpha\to\infty$. |
| Lean checked | Escape from bounded intervals | Companion Proposition 8.3, Compensator.escape. Pointwise collapse and a vanishing fluctuation scale suffice. Compensator.Point.escape_atTop uses $g_\alpha\to\infty$. |
| Lean checked | Real part of the characteristic function | FlatCase.frequency_expansion combines the linear and nonlinear first-order terms after removal of both cutoffs. The retained double integral has second moment $v_0g_\alpha/(2\pi)+o(\tau+g_\alpha)$. |
| Lean checked | Absolute contraction for signed tests | Sharp.Expansion.absolute_contraction_square proves the squared bound in (8.8). The same majorant controls both mixed terms in the expansion of the characteristic function. |
| Lean checked | Sharp rate for signed tests | FlatCase.signed_rate uses frequencies 1 and 2 for any bounded integrable Borel test with $\int h^2>0$. No sign condition or nonzero integral is required. |
| Lean checked | Sharp first Wasserstein rate for $g_\alpha\to0$ | Companion Proposition 8.4, Sharp.Bias.uniform_rate for $\int h>0$. The convex test and a restricted ordered integral give a lower bound with constants independent of the coupling sequence. |
| Lean checked | Uniform bridge moments and exponential approximation | Companion Proposition 4.3. Ordered.uniform_bridge_estimate chooses the constants before $\tau$ and the admissible approximation before the Poisson kernel and endpoints. Ordered.proposition_power, Ordered.bridge_prop and Ordered.ExpData give the component estimates. |
| Lean checked | Restricted estimates and uniform moments | Ordered.AdmissibleData, Ordered.uniform_bridge_power and Positive.Moment.orderedL2_fourth. |
| Lean checked | Sharp threshold and converse | Threshold.tightness, Threshold.critical_escape and Threshold.gaussian_iff. Companion.sharp includes the precise hypotheses for nonnegative tests. |
| Lean checked | Second order characteristic function expansion | Sharp.Expansion.characteristic_limit and Sharp.Expansion.second_order for a fixed cap. |

The [coverage index](verification/COVERAGE.md) records each margin mark and the source declarations. A checked theorem may use a different proof from the paper. In particular Lean proves the tested limit through the finite cutoff equations and convergence at deterministic points. Flat.cutlemma supplies the uniform estimates separately.

## How the argument changed

1. The main proof cuts at $z=\beta_\alpha^{-1}$, chooses $p=(\alpha+2)/2$ and keeps the factors $(p-\alpha)^{-1}$ and $(2-p)^{-1}$ explicit. Together they give the dimensionless parameter $g_\alpha$. The comparison controls a difference of random variables on one probability space.
2. The first Wasserstein argument separates the error in the linear term from the comparison with the solution. The lower bound for the linear term alone does not imply a lower bound for the solution. Corollary 4.2 uses an additional smallness condition.
3. The companion retains higher orders. Section 8.5 compares characteristic functions at two frequencies. The difference between the two normalized cosine corrections isolates $\tau v_0\log(2)/2$ up to a remainder $o(\tau+g_\alpha)$. A second linear combination isolates $g_\alpha$. This gives the lower bound even when $\int h=0$. The independent proof in Section 8.6 uses one convex function. Its linear contribution is bounded below by a positive multiple of the index gap. If the nonlinear term can dominate, a second compensated integral detects a contribution of order $g_\alpha$ on a bounded set. This argument can be checked separately from the positive-$g$ series calculation.
4. The flat specialization removes the nonlinear-observable and general-initial-data claims. The pointwise proof now needs only the mean-square comparison of independent products and a lognormal approximation. The spatial proof uses the centered linear observation directly.

We also computed the joint limit with the normalized stable noise. In the restricted expansion only the first integral contributes to the cross moment with the input. Its coefficient tends to one. The limit of the total variance is $\sigma_g^2\|B\|_2^2$, so the remaining Gaussian component has variance $(\sigma_g^2-1)\|B\|_2^2$. This computation uses second moments only after restriction.

## Prior results used

The following references are to [Jiménez and Mian, arXiv:2612.19663v1](https://arxiv.org/pdf/2612.19663v1). The citation numbers in the two manuscripts refer to that version.

| Source | How it enters v0.1 |
| --- | --- |
| Theorem 1.1 | Comparison with the growing-box stable limit at fixed index. Its hypothesis concerns the box size, and is not used to infer the planar Gaussian limit. |
| (2.4), Lemmas 2.1–2.2 | Positive compensated series, removal of large jumps and comparison of lower cutoffs. The main paper works at a moving upper cutoff. |
| (2.10)–(2.13), Lemma 2.3 | Integration over the starting point, composition of transition kernels and moment bounds. The companion tracks the dependence on both exponents. |
| (2.21), Lemmas 3.1–3.2 | Expansion over large marks and separation of the linear term. The main proof accommodates signed spatial tests. |
| (A.3), Lemmas A.1–A.2 | Compensated Poisson estimates. The companion gives the Hilbert-space amplitude split with explicit normalization. |
| Appendix B | The StablePAM Lean library supplies the random measure framework, cutoff construction and Wasserstein convention. |

Section 2.1 of each manuscript compares the SDE limits of Li, Fu and Liu and Deng, Schilling and Xu, the semilinear Hilbert-space result of Fu and Wan, and the heat equation criterion of Chong and Delerue. These comparisons do not enter the proof. The finite-variance condition in the last comparison is checked only after restricting the normalized jump sizes.

## Remaining questions

- The existence and law of a nondegenerate limit at the threshold under a different normalization remain open here. No time-path limit or critical stochastic heat flow is claimed.

## Review of v0.1

The [review report](REVIEW.md) records the initial five checks and the subsequent review of the manuscripts and Lean statements. The revisions give the argument for the full stochastic integral, justify the pairing in Section 8.6 by two insertions, and keep the small-scale assumption explicit in the escape proof. The finite-family noise limit is now a named library theorem, [Joint.noise_limit](lean/NonlinearEW/JointLaw.lean).

The later review identified a quantifier error in `Ordered.bridge_prop` and `Ordered.uniform_bridge_power`. A fixed law and Poisson kernel determine the intensity. We moved their binders inside the small-$\tau$ assertion and added checks to [Audit.lean](lean/Audit.lean). The constants in [the explicit estimate](lean/NonlinearEW/OrderedPropPower.lean) are independent of the choice of probability space. The main field theorem uses `Ordered.proposition_power`, which already had the required order.

The companion gives the weighted heat-kernel argument for Lemma 5.1, spells out the integrable marginal in Lemma 8.1 and uses the absolute contraction in (8.8). The signed rate requires positive $L^2$ norm. The coupling threshold and the limiting Gaussian coefficient are unchanged.

## AI assistance

Juan Jimenez directed the research. AI assistance included developing and testing arguments, adapting the flat case, preparing the manuscripts, writing Lean declarations, comparing references and running checks. This log summarizes the mathematical work for this version. The formal verification concerns the Lean statements. Author and referee review of the manuscripts is separate.
