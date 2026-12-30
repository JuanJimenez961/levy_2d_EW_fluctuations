# Internal reviews of the flat case

**v0.1 · 30 December 2026 · AI-assisted review**

The reviewers found no counterexample to the stated main theorems under their hypotheses. They found gaps in the written justifications, two easy ways to overstate a result, and several differences between the wording of a claim and what a single Lean declaration proves. The changes below keep the stated coupling threshold and the limiting law.

The review covered the [main paper](manuscript/main.pdf), the [analytic companion](manuscript/companion.pdf) and the [Lean library](lean/README.md). Five AI reviewers using the same model worked separately on the same initial version. Each was asked to look for counterexamples and report missing hypotheses. Two of them reread the revised proof passages. The checks overlap, but each reviewer had a different assignment. Shared errors remain possible. These were internal checks under the direction of Juan Jimenez. Four AI reviewers using the same model made a further pass over both manuscripts and the formal statements. This later review found the quantifier error described below. There has been no external peer review as part of this process.

## 1. Construction and weak coupling

**Does the limit of the positive cutoff solutions solve the equation with the full compensated noise?**

Pointwise convergence in mean does not by itself permit passage under a stable integral. Section 2 of the [main paper](manuscript/main.tex) now constructs one predictable version on all finite time intervals. At each fixed terminal point, the difference of two cutoff convolutions is a martingale evaluated at its terminal time. Applying the jump formula to $\sqrt{1+x^2}-1$ controls the integral of $\min(|G|^2,|G|)$ for the difference $G$ of the integrands, in probability. Fatou's lemma and localization give the full stochastic integral without requiring a finite moment of order $\alpha$ for the solution. This identifies the chosen mean-one solution. Uniqueness among arbitrary mild solutions is outside the claim.

The comparison allows signed tests and singular covariance matrices. The Gaussian convergence of the noise needs $F\in L^1\cap L^2$. The two-sided rate in Proposition 4.1 is stated for bounded heat tests with positive variance.

## 2. Positive coupling and the coefficient

**Do the ordered integrals, endpoint conventions and fourth moments give the claimed coefficient, even when the jump configurations overlap?**

The review examined the subset constraints with zero, one and two fixed endpoints, the smallest-gap recursion, the restriction of the kernels and the four-copy estimate. The companion now makes the Borel assumptions and direction of parabolic rescaling explicit. Writing the old coordinates as $(b s,\sqrt b\,y,b v)$ changes the effective parameter to $g_\alpha b^{2-\alpha}$.

Appendix A identifies the prescribed cutoff in the formal proof of Lemma 5.1 and where the two end functions are evaluated. The proof of Lemma 6.1 in Lean uses a different subdivision of time. The shared assertion is the quantitative estimate. The unscaled pointwise law is a marginal statement and gives no joint pointwise field limit.

## 3. Spatial convergence and the input noise

**Does the proof work for an unbounded countable set of observation times, for instance the positive integers?**

One common finite horizon cannot cover such a set. The proof of companion Theorem 1.3 now constructs each coordinate using short intervals, independence and heat kernel composition. A countable intersection gives simultaneous membership for a given field. For tightness, the noise has its own space-time bound. The estimates for the solution use a separate finite horizon for each time, and the errors in the compact sets are summable. This establishes the product topology in the statement. Path convergence would require a separate argument.

The proof also states the integrability condition for the Hilbert-space estimate and justifies removal of the lower cutoff. The appendix explains the equivalent Fourier conventions. In the joint Gaussian law, taking $F=-B_{t,h}$ leaves variance $(\sigma_g^2-1)\|B_{t,h}\|_2^2$. This vanishes at $g=0$, a check on the covariance with the input noise.

## 4. Escape and sharp rates

**Which assumption rules out a vanishing spatial fluctuation above the threshold?**

The escape argument in Section 8.4 requires $a_\alpha\to0$. For $\beta_\alpha=1$ one has $g_\alpha\to\infty$ and $a_\alpha\to\infty$. Positivity and mean one give $\mathbb E|Y_\alpha|\le 2\|h\|_1/a_\alpha\to0$. This counterexample explains why pointwise collapse alone cannot give escape. The theorem already imposed the scale condition. The proof now repeats it at the point of use. It also shows how the small-interval bound gives uniform tightness for all indices sufficiently near two.

**Is ordinary square-integrable chaos orthogonality available in the convex lower bound?**

No. Even on a fixed nonempty mark band, the unrestricted second kernel contains $\|\rho_s\|_2^2=1/(4\pi s)$ integrated down to $s=0$. In Section 8.6 the revised proof pairs the nonlinear remainder with a restricted double integral. The restricted kernel is bounded on a set of finite intensity. Together with an $L^p$ bound for the remainder with $p>1$, this justifies two applications of the Mecke formula. The lower cutoff is removed by contraction at fixed index and upper cutoff. The comparison for deleting large jumps would have a divergent cost at zero.

The convex argument assumes $\int h>0$. The two-frequency argument in Section 8.5 also handles sign-changing tests of zero integral when $\|h\|_2>0$.

## 5. Correspondence with Lean and reproducibility

The [index](verification/COVERAGE.md) distinguishes the nonnegative-test results from [the signed estimate](lean/NonlinearEW/FlatCaseFrequency.lean). It now cites the general rescaling in [the concentration argument](lean/NonlinearEW/PAMConcentration.lean) and [the small-interval bound](lean/NonlinearEW/SmallBall.lean). The joint Gaussian limit that previously appeared as an anonymous example now belongs to the library as [Joint.noise_limit](lean/NonlinearEW/JointLaw.lean). It is included in the library-wide axiom check and kernel replay.

The saved report now records the module Lean assigns to each selected declaration. The source check compares these full names and modules with the linked files. Checking the mathematical correspondence between the formal statement and the prose still requires reading both.

### Why the kernel bound matters

The proof guide and research log now specify a bounded kernel in the linear rate estimate. An example shows why $L^1\cap L^2$ alone does not give this rate. Take

$$
F(s,y)=
\begin{cases}
s^{-1/2}(\log(1/s))^{-3/4} & 0<s<e^{-1},\ y\in[0,1]^2,\\
0 & \text{otherwise}.
\end{cases}
$$

This kernel lies in $L^1\cap L^2$ and $\|F\|_2^2=2$. Put $\tau=2-\alpha$. With $u=\log(1/s)$,

$$
\int F^{2-\tau}=\int_1^\infty e^{-\tau u/2}u^{-3/2+3\tau/4}\,du
=2-\sqrt{2\pi\tau}+O(\tau).
$$

Indeed, replacing $u^{3\tau/4}$ by one costs $O(\tau)$ by integration against an integrable power times $\log u$. Extending the integral of $(1-e^{-\tau u/2})u^{-3/2}$ to zero costs $O(\tau)$, and integration by parts gives $\sqrt{2\pi\tau}$ on the full half-line. By the normalized exponent in the proof of main Lemma 3.1, the logarithm of the characteristic function at one is $(-1/2+O(\tau))\int F^{2-\tau}$ since $F\ge0$. Hence the expectation of the 1-Lipschitz test $\cos x$ differs from its Gaussian limit by $e^{-1}\sqrt{\pi\tau/2}+O(\tau)$. Therefore the distance for this fixed kernel cannot be $O(\tau)$. This example is an analytic check outside the marked Lean results.

## Follow-up review

### The order of quantifiers in Proposition 4.3

The original statements of [Ordered.bridge_prop](lean/NonlinearEW/OrderedPropPower.lean) and [Ordered.uniform_bridge_power](lean/NonlinearEW/OrderedUniformPower.lean) fixed the law $P$ and the Poisson kernel $N$ before asking for a sufficiently small $\tau$. To see the problem, take a time interval of length one, a square of area one, and marks larger than two. The expected count is

$$
\mathbb E_P N\big((0,1]\times[0,1]^2\times(2,\infty)\big)
=\int_2^\infty \alpha z^{-1-\alpha}\,dz=2^{-\alpha}.
$$

The left side is fixed and the right side is injective in $\alpha$. For this pair $(P,N)$ the hypothesis can hold at most at one positive index. A small enough interval of $\tau=2-\alpha$ avoids that index. The original implications were therefore vacuous even though their proofs passed the kernel check.

The revised statements quantify $P$ and $N$ after the index. The [explicit estimate](lean/NonlinearEW/OrderedPropPower.lean) fixes $C,c$ before the limit. For each duration, it chooses the approximation before the noise and the endpoints. The proof uses `Ordered.proposition_power`, which already supplied uniform estimates for the proof of the main field theorem. Removing the two original declarations in a separate test left that proof intact.

[Audit.lean](lean/Audit.lean) applies each of the three estimates to its required type. It also checks that for any $0<\tau<1$ and $\kappa>0$ one can take $\alpha=2-\tau$, $\beta=(\kappa\tau^2/\alpha)^{1/\alpha}$ and a Poisson kernel with the stated intensity. The last example in the audit chooses one $\delta>0$ for the entire range $0<\kappa\le G<g_*$ with $G$ fixed. For each such $\kappa$ and $0<\tau<\delta$ it constructs a Poisson law and applies both estimates on that law. In a separate test the type checks rejected both old statements, a choice of constants made after $\tau$, and an approximation chosen after the noise and endpoints.

### Signed tests and absolute values

The test $h=\mathbf 1_{\{0\}}$ vanishes almost everywhere. The first Wasserstein distance is then zero, although the function is nonzero at a point. The abstract and the rate statement now both require $\|h\|_2>0$. The main corollary also states the positive heat variance explicitly.

For $D_M(e)=\int |F(e,e')q_{e'}|\,d\eta_M(e')$, the bound in (8.8) controls $\int D_M^2\,d\eta_M$. Since $|\exp(iu q_e)-1|\le |u q_e|$, this bounds each mixed contribution by $u^2\int D_M^2\,d\eta_M$. [Sharp.Expansion.absolute_contraction_square](lean/NonlinearEW/CorrectionEnergyContraction.lean) proves the squared estimate with the absolute value inside the integral.

A finite example shows why a signed estimate alone would be insufficient for general kernels. Give two atoms at each of two times unit mass. The earlier-to-later block is $F=\left(\begin{smallmatrix}4&-2\\-2&1\end{smallmatrix}\right)$ and $q=(1,2)$ at both times. Then $Fq=0$. At frequency $\pi$, the difference vector is $\Delta=(-2,0)$, so $F\Delta=(-8,4)$. The mixed sum $\sum_i e^{i\pi q_i}(F\Delta)_i^2$ is $-48$. This tests the inference for signed kernels. The example makes no claim about realizability by a heat kernel.

### Two proof details

In Lemma 5.1 the heat evolution of a bounded initial function may fail to be square integrable. For example, $P_s(\cos x_1)=e^{-s/2}\cos x_1$ on the plane. The proof weights its square by the heat evolution of the absolute value of the other end function. The integrated squared difference over span $w$ is $O(w)$ whenever one end is integrable. Lemma 8.1 multiplies the epigraph integrand by $e^{-u}$ before applying Prékopa's theorem. Its integral is $\mathbb E e^{-T(E)}\le1$.

## Repeating the checks

The [finite calculations](verification/review_checks.py) enumerate 4,774 binary configurations of up to five vertices, including ties, and test the subset and alternating-sum identities. They also check 1,188 instances of the two-frequency algebra with exact fractions. At $g=2$, evaluating each series through degree 40 agrees with inversion of the exponential integral to relative tolerance $10^{-13}$. A further 225 rational calculations check the weighted square identity and inequality on a two-state chain. The signed example above is also checked exactly. Finite checks cannot establish the asymptotic estimates.

The earlier source check rejected seven deliberate inconsistencies. On a fresh temporary copy, the revised check rejected thirteen changes introduced one at a time. These included incorrect counts, an unexpected axiom, a changed Gaussian source, misplaced quantifiers in the three printed types, a proof placeholder, a link to the wrong module and missing marks. The restored sources passed again. The [verification record](verification/README.md) describes the two Lean reports, kernel replay, dependency hashes and PDF link checks. The initial checksum list had SHA-256 digest `89158ddfb4d007cfcba03fffd39079994754c5024444e6891032bcf3daf500ac`.
