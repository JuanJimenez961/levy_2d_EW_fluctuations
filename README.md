# Edwards–Wilkinson fluctuations of the 2d parabolic Anderson model with stable Lévy noise at the critical index α = 2

**Juan Jimenez · v0.1 · Flat initial condition**

[![Zenodo DOI for v0.1](https://zenodo.org/badge/DOI/10.5281/zenodo.25778043.svg)](https://doi.org/10.5281/zenodo.25778043) · [How to cite](#authorship-and-citation)

[Main paper, 12 pages](manuscript/main.pdf) · [LaTeX](manuscript/main.tex) · [Current companion source](manuscript/companion.tex) · [Earlier companion PDF, 37 pages](manuscript/companion.pdf) · [Lean guide](lean/README.md) · [Research log](RESEARCH_LOG.md) · [Review report](REVIEW.md)

The page links below refer to the bundled PDFs. The companion LaTeX source includes later revisions.

**Research in progress.** This preliminary version is part of an ongoing research project. We plan to make future versions easier to read by explaining the main ideas behind the proofs and working through more of the intermediate estimates.

**AI and formal verification.** Under the guidance of Juan Jimenez, AI tools generated most of the text in both manuscripts and the accompanying documentation. Jimenez edited parts of the drafts and verified the main calculation. Lean checked its formal proof. See the [AI and Lean disclosure](#ai-and-lean-disclosure).

## Simulated fluctuations

![Five heat maps of normalized fluctuations evolving from time 0 to 1 for α = 1.3, 1.5, 1.7, 1.8 and 1.99](assets/ew-fluctuations.gif)

The panels show $Y_\alpha=(u_\alpha-1)/a_\alpha$ for $\beta_\alpha=2-\alpha$. They share the same random inputs and color scale. Each panel shows one realization on a finite grid. The Gaussian limit below concerns spatial averages.

## Solution at fixed coupling

![Five heat maps of the unscaled solution at fixed β = 1 evolving from time 0 to 1 for α = 1.3, 1.5, 1.7, 1.8 and 1.99](assets/fixed-coupling.gif)

The colors show the unscaled solution $u_\alpha$ on a logarithmic scale. Here $\beta=1$ multiplies stable noise with log Laplace exponent $q^\alpha/2$ per unit space-time volume. In the paper's noise convention, this corresponds to $\beta_\alpha=[2\alpha\Gamma(-\alpha)]^{-1/\alpha}$.

## Main theorem

We study the spatial fluctuations of the 2d parabolic Anderson model as the stable index approaches two from below. If the coupling $\beta_\alpha$ tends to zero faster than $2-\alpha$, the normalized fluctuations converge to a Gaussian Edwards–Wilkinson (EW) field with noise coefficient one. If $\beta_\alpha=b(2-\alpha)$ with $0<b<b_\ast$, the limiting field is still Gaussian and its noise coefficient is strictly larger than one. The companion determines both the coefficient and the [threshold](#sharp-rates-and-the-coupling-threshold) $b_\ast$.

For $1<\alpha<2$, let $u_\alpha$ denote the mean-one predictable mild solution obtained by removing the lower jump cutoff. It solves the following equation on $\mathbb R^2$ with flat initial data.

$$
\partial_t u_\alpha=\tfrac12\Delta u_\alpha+\beta_\alpha u_\alpha\,\dot\xi^{(\alpha)},
\qquad u_\alpha(0,x)=1.
$$

Here $\xi^{(\alpha)}$ is centered, spectrally positive $\alpha$-stable space-time white noise. Its jumps have intensity $ds\,dy\,\alpha z^{-1-\alpha}\,dz$ for $z>0$. We compensate all jumps and use no spatial mollifier. The coupling $\beta_\alpha>0$ is deterministic. Write $\tau=2-\alpha$ and $r_\alpha=(\tau/\alpha)^{1/\alpha}$. Define the fluctuation scale $a_\alpha$ and the coupling parameter $g_\alpha$ by

$$
a_\alpha=\frac{\beta_\alpha}{r_\alpha}
=\left(\frac{\alpha\beta_\alpha^\alpha}{\tau}\right)^{1/\alpha},\qquad
g_\alpha=\frac{\alpha\beta_\alpha^\alpha}{\tau^2}.
$$

Write $Y_\alpha(t)=(u_\alpha(t,\cdot)-1)/a_\alpha$. For a bounded integrable real Borel function $h$, its spatial average is

$$
\langle Y_\alpha(t),h\rangle
=\frac{1}{a_\alpha}\int_{\mathbb R^2} h(x)\big(u_\alpha(t,x)-1\big)\,dx.
$$

### Weak coupling

**[Main paper, Theorem 1.1](manuscript/main.pdf#page=2).** Suppose $\beta_\alpha=o(2-\alpha)$, or equivalently $g_\alpha\to0$. As $\alpha\uparrow2$, for any finite family of positive times $t_j$ and tests $h_j$ as above,

$$
\left(\langle Y_\alpha(t_j),h_j\rangle\right)_{j=1}^m
\ \Longrightarrow\
\left(\int_0^{t_j}\int_{\mathbb R^2}
 (P_{t_j-s}h_j)(y)\,W(ds,dy)\right)_{j=1}^m.
$$

Here $P_t$ is the heat semigroup with generator $\Delta/2$. One Gaussian space-time white noise $W$ drives all the observations. The right-hand side gives the spatial averages of the solution of

$$
\partial_t V_0=\tfrac12\Delta V_0+\dot W,\qquad V_0(0,\cdot)=0.
$$

### The larger range of couplings

**[Companion, Theorem 1.1](manuscript/companion.pdf#page=3).** Suppose $g_\alpha\to g\in[0,g_\ast)$, where $g_\ast=4\pi e^{-\gamma_{\mathrm E}}$ and $\gamma_{\mathrm E}$ is Euler's constant. For every $r>0$ and every finite collection of positive times, we have joint convergence in law

$$
Y_\alpha(t)\ \Longrightarrow\ V_g(t)
\quad\text{in }H^{-r}_{\mathrm{loc}}(\mathbb R^2).
$$

The limiting field $V_g$ solves the additive stochastic heat equation

$$
\partial_t V_g=\tfrac12\Delta V_g+\sigma_g\dot W_g,\qquad V_g(0,\cdot)=0.
$$

Here $W_g$ is Gaussian space-time white noise. Set $A_0=0$ and $\sigma_0=1$. For $0<g<g_\ast$, the constants $A_g>0$ and $\sigma_g>0$ are uniquely determined by

$$
\int_{A_g}^{\infty}\frac{e^{-w}}{w}\,dw=\log\frac{g_\ast}{g},
\qquad
\sigma_g^2=\frac{4\pi A_g e^{A_g}}{g}.
$$

**At a single point**, for fixed $t>0$ and $x\in\mathbb R^2$, the unscaled solution satisfies

$$
u_\alpha(t,x)\ \Longrightarrow\ \exp\!\left(\sqrt{A_g}\,Z-A_g/2\right),
\qquad Z\sim\mathcal N(0,1).
$$

The pointwise limit is one for $g=0$ and lognormal for $0<g<g_\ast$. This is a marginal limit at one point. The Gaussian limit describes spatial averages of the centered and rescaled solution. It cannot be evaluated at a point by the usual heat kernel integral. At each fixed positive time, $V_g(t)$ is a random distribution and almost surely lies outside $L^2_{\mathrm{loc}}(\mathbb R^2)$.

## Joint law with the driving noise

**[Companion, Theorem 1.3](manuscript/companion.pdf#page=4).** In the same range $0\le g<g_\ast$, the normalized stable noise $r_\alpha\xi^{(\alpha)}$ converges to $W$. The joint limit identifies which part of the fluctuation comes from $W$. With $W'$ an independent Gaussian white noise,

$$
\sigma_g W_g=W+\sqrt{\sigma_g^2-1}\,W'.
$$

For a real space-time test $F\in L^1\cap L^2$ on $(0,\infty)\times\mathbb R^2$ and a bounded integrable real Borel function $h$, set $B_{t,h}(s,y)=(P_{t-s}h)(y)$ for $0<s<t$ and zero otherwise. Then

$$
\left(r_\alpha\xi^{(\alpha)}(F),\langle Y_\alpha(t),h\rangle\right)
\ \Longrightarrow\
\left(W(F),\,W(B_{t,h})+\sqrt{\sigma_g^2-1}\,W'(B_{t,h})\right).
$$

This holds jointly for any finite family of tests and positive times. For $F=B_{t,h}\ne0$, the limiting correlation is $1/\sigma_g$. The independent term vanishes at $g=0$ and has a strictly positive coefficient for $0<g<g_\ast$.

For example, $\beta_\alpha=2-\alpha$ gives $g=2$. Numerically $A_2\approx0.19097$ and $\sigma_2^2\approx1.45236$. The limiting fluctuation is approximately $W(B_{t,h})+0.673\,W'(B_{t,h})$. The independent term contributes about $31\%$ of its variance. The subscripts on $A_2$ and $\sigma_2$ refer to $g$.

For any countable set of fixed times $I\subset(0,\infty)$, the joint convergence in law

$$
\left(r_\alpha\xi^{(\alpha)},(Y_\alpha(t))_{t\in I}\right)
\ \Longrightarrow\ \left(W,(V_g(t))_{t\in I}\right)
$$

holds in $H^{-q}_{\mathrm{loc}}(\mathbb R^3)\times\prod_{t\in I}H^{-r}_{\mathrm{loc}}(\mathbb R^2)$ for $q>3/2$ and $r>0$. We extend both noises by zero to negative times. This product topology records the fields at the specified times. Convergence of continuous-time paths is a separate question.

## Sharp rates and the coupling threshold

Fix $t>0$ and a bounded integrable Borel function $h\ge0$ with $\int h>0$. Write $X_\alpha=\langle Y_\alpha(t),h\rangle$. [Companion, Theorem 1.2](manuscript/companion.pdf#page=4) and the [converse on page 5](manuscript/companion.pdf#page=5) use compactly supported tests for the threshold statements. The Lean proofs use the wider [class of bounded integrable tests](lean/NonlinearEW/Flat.lean) stated here.

- For each $0\le g<g_\ast$, the limit $X_\alpha\Rightarrow\sigma_g W(B_{t,h})$ holds exactly when $\beta_\alpha/(2-\alpha)\to\sqrt{g/2}$. For $\beta_\alpha=b(2-\alpha)$ with $b>0$, the threshold is $b_\ast=\sqrt{2\pi e^{-\gamma_{\mathrm E}}}$.
- If $a_\alpha\to0$, the family is tight exactly when $\limsup_{\alpha\uparrow2}g_\alpha<g_\ast$. If also $\liminf_{\alpha\uparrow2}g_\alpha\ge g_\ast$, then $|X_\alpha|\to\infty$ in probability.

**Sharp rate for signed tests.** If $g_\alpha\to0$, the first Wasserstein distance between the laws of $\langle Y_\alpha(t),h\rangle$ and $W(B_{t,h})$ is bounded above and below by positive multiples of $\tau+g_\alpha$. The constants depend only on $t$ and $h$. This holds for every bounded integrable real Borel function with $\|h\|_2>0$, even if $\int h=0$. One example is the difference of the indicators of two disjoint unit squares.

## AI and Lean disclosure

In addition to drafting most of the text, AI tools helped Juan Jimenez develop and check the mathematical arguments, write the Lean proofs and compare the formal statements with the manuscripts.

We use Lean to increase confidence in the mathematical results. Lean’s kernel checks each proof against its formal statement. Comparing the hypotheses, definitions and conclusions of that statement with the manuscript requires mathematical judgment. A discrepancy can remain even when every formal proof passes.

**Multi-persona audit.** Five AI reviewers using the same model examined the first v0.1 draft separately. Four looked for counterexamples to the weak-coupling limit, the positive-coupling estimates, the spatial and joint limits, and the sharp rate and threshold. The fifth compared the manuscripts with the Lean declarations. Two reviewers then rechecked the revised proof passages.

**Follow-up audit.** Four AI reviewers found that two Lean statements for [companion Proposition 4.3](manuscript/companion.pdf#page=16) fixed the noise before taking the limit. We [corrected the order of the quantifiers](REVIEW.md#the-order-of-quantifiers-in-proposition-43) and added [checks of the theorem types](lean/Audit.lean). The [uniform bridge estimate](lean/NonlinearEW/OrderedPropPower.lean) now states which constants are independent of the noise. We also proved the [absolute contraction estimate](lean/NonlinearEW/CorrectionEnergyContraction.lean) used for signed tests.

Juan Jimenez reports that a separate review of this work with **Opus 5.6** was favorable.

The [review report](REVIEW.md) documents the multi-persona audit and its follow-up. These internal checks can miss shared errors and do not constitute independent human peer review.

We welcome comments and corrections, especially where the formal statements and the manuscripts may differ. The [coverage index](verification/COVERAGE.md) links each marked result to its Lean declarations. The [verification record](verification/README.md) describes the checks and their limitations.

## Where the proofs start

[FlatCaseSolution](lean/NonlinearEW/FlatCaseSolution.lean) constructs the predictable solution on a complete probability space. [ConfigComplete](lean/NonlinearEW/ConfigComplete.lean) constructs the Poisson random measure. [MildBridge](lean/NonlinearEW/MildBridge.lean) identifies the cutoff limit with the mild solution. [PAMIntegral](lean/NonlinearEW/PAMIntegral.lean) identifies its stochastic convolution with the Daniell integral of the same stable noise.

- **Main paper.** [Flat.lean](lean/NonlinearEW/Flat.lean) proves the joint tested limit. [FlatRates](lean/NonlinearEW/FlatRates.lean) gives first Wasserstein convergence and [HeatVariance](lean/NonlinearEW/HeatVariance.lean) proves positivity of the limiting variance for $\|h\|_2>0$. For a heat test of positive variance, Proposition 4.1 gives a [two-sided bound of order $\tau$ for the linear integral](lean/NonlinearEW/LinearWasserstein.lean) and an [upper bound for the solution](lean/NonlinearEW/FlatPower.lean). [FlatSmall](lean/NonlinearEW/FlatSmall.lean) proves the two-sided order $\tau$ bound in Corollary 4.2 for $\beta_\alpha=o(\tau^2)$.
- **Spatial and pointwise limits.** [Companion.main](lean/NonlinearEW/Companion.lean) gives the spatial limit and the one-point law in companion Theorem 1.1. [FlatCase.main and FlatCase.ew_iff](lean/NonlinearEW/FlatCase.lean) use the [Gaussian white noise](lean/NonlinearEW/IsoWhite.lean) constructed on a second probability space. [Lemma 5.1](lean/NonlinearEW/PositiveSpatialNormal.lean) and [Lemma 6.1](lean/NonlinearEW/OrderedStrongFlat.lean) give uniform spatial and one-point estimates under the hypotheses in the [proof map](RESEARCH_LOG.md).
- **Joint convergence.** [SobolevJoint](lean/NonlinearEW/SobolevJoint.lean) and [FlatCase.joint](lean/NonlinearEW/FlatCaseThreshold.lean) cover weak coupling. [FlatCase.joint_tested and FlatCase.joint_positive](lean/NonlinearEW/FlatCaseCoupled.lean) give the tested and local Sobolev limits throughout $0\le g<g_\ast$.
- **Rates and threshold.** [Companion.sharp](lean/NonlinearEW/Companion.lean) and [FlatCase.sharp](lean/NonlinearEW/FlatCaseThreshold.lean) give the rate, tightness and escape results for $h\ge0$ with $\int h>0$. [FlatCase.signed_rate](lean/NonlinearEW/FlatCaseFrequency.lean) uses a [characteristic function argument](lean/NonlinearEW/CorrectionResult.lean) at frequencies 1 and 2. The [convex test argument](lean/NonlinearEW/BiasRate.lean) applies when $\int h>0$.

### Reading the Lean marks

Click a mark in the left margin of either PDF to see the corresponding Lean declarations and their scope in Appendix A of the [main paper](manuscript/main.pdf#page=10) or the [companion](manuscript/companion.pdf#page=33). Click the result number in the table to return.

## Reproduce the checks

Both LaTeX sources have inline bibliographies. Use Make, Python 3.9 or later, shasum, pdfLaTeX with latexmk, elan and the pinned Lean 4.36.0 toolchain. To check the files exactly as supplied, verify the checksums before rebuilding the PDFs. Run these commands from the project root.

~~~sh
shasum -a 256 -c verification/SHA256SUMS
(cd lean && lake exe cache get)
(cd lean/.lake/packages && shasum -a 256 -c ../../../verification/dependencies.sha256)
make paper
make audit
make replay
make check
python3 verification/review_checks.py
~~~

The first checksum command checks the distributed files. The second checks 444 source and configuration files for the two direct dependencies in a standard Lake installation. The build and proof checks use Lean. The last two commands inspect the saved records and run finite mathematical checks. See the [verification guide](verification/README.md) for a fresh comparison of the reports and the optional PDF link check.

A clean build requires network access to obtain the dependencies. The formalization builds on [StablePAM](https://github.com/JuanJimenez961/stablePAM-lean/tree/2869ddcdb821634f435cc014be8bed6bbe61d618). It also uses [Lévy integration](lean/NonlinearEW/Source/README.md), with a pinned core and eight Gaussian source files included in this release. The [verification record](verification/README.md) describes the local run.

## Authorship and citation

Please cite [v0.1](https://github.com/JuanJimenez961/levy_2d_EW_fluctuations/releases/tag/v0.1) if you use the Lean formalization or either preliminary manuscript.

> Jimenez, J. (2026). *Edwards–Wilkinson fluctuations of the 2d parabolic Anderson model with stable Lévy noise at the critical index α = 2. Flat initial condition* (v0.1) [Software]. Zenodo. [https://doi.org/10.5281/zenodo.25778043](https://doi.org/10.5281/zenodo.25778043)

<details>
<summary>BibTeX</summary>

~~~bibtex
@software{jimenez_2026_25778043,
  author       = {Jimenez, Juan},
  title        = {{Edwards--Wilkinson} fluctuations of the 2d parabolic {Anderson}
                  model with stable {L\'evy} noise at the critical index
                  {$\alpha = 2$}. {Flat} initial condition},
  year         = {2026},
  month        = dec,
  organization = {Zenodo},
  version      = {v0.1},
  doi          = {10.5281/zenodo.25778043},
  url          = {https://doi.org/10.5281/zenodo.25778043}
}
~~~

</details>

For a specific theorem, name the main paper or the companion and give the theorem number. The two manuscripts use separate numbering.

To cite the project across all versions, use [10.5281/zenodo.25778042](https://doi.org/10.5281/zenodo.25778042).

[Citation metadata](CITATION.cff) · [Research log](RESEARCH_LOG.md) · [Changes](CHANGELOG.md)
