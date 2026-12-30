# Changes

## v0.1 · Flat initial data

- State and prove the joint weak-coupling limit on bounded integrable tests.
- Add first Wasserstein convergence, the sharp rate for the linear term and a two-sided bound for the solution in a smaller coupling range.
- Include the analytic companion on the limiting coefficient, spatial regularity, tightness threshold and full weak-coupling rate.
- Specify the results used from Jiménez and Mian and add the SDE and semilinear SPDE comparisons to both papers.
- Link each numbered result in the left margin to its Lean coverage row in Appendix A.
- Formalize the solution upper bound in Proposition 4.1 and the two-sided order in Corollary 4.2 for positive heat variance.
- Include Lean sources, pinned dependencies, the axiom audit, the research log and a verification record.

### Local Lean revision

- Integrate the pinned Lévy library and the local Gaussian white noise sources. Keep the stable integrator and the Gaussian target separate.
- Prove the uniform cutoff estimates, identify the predictable mild solution and derive positive variance for nonzero tests.
- Prove local negative Sobolev convergence for the noise and the weak-coupling solution, including a joint realization of the limiting coordinates.
- Add the configuration series, ordered-integral estimates, concentration theorem and compensated jump estimates.
- Derive a sixth-power bound for the clipped point mass and the escape criterion for spatial averages. Add direct proofs to the companion.
- Prove the uniform bridge moment, bounds on ordered integrals and the two-sided Wasserstein estimate of order $\tau+g_\alpha$.
- Prove the subcritical Gaussian spatial limit and the one-point lognormal law for the predictable solution. Combine them in Companion.main.
- Prove the sharp tightness criterion and Gaussian converse. Collect them with the two-sided rate for nonnegative tests of positive integral in Companion.sharp.
- Verify the fixed-cap characteristic function expansion and its smaller remainder.
- Extend the source audit to nested modules and check the dependencies of every local declaration.
- Construct the completed Poisson space and filtered Gaussian white noise. State both main theorems for the constructed solution and target.
- Prove the uniform spatial normal approximation and the pointwise Wasserstein estimate in companion Lemmas 5.1 and 6.1.
- Express the necessary and sufficient condition on the coupling directly in terms of $\beta_\alpha/(2-\alpha)$.
- Prove the first-order characteristic function expansion for the full mild solution. Use it to extend the sharp rate to all bounded integrable Borel tests of positive $L^2$ norm, including those of integral zero.
- Identify localized Fourier coordinates with Gaussian integrals and prove the corresponding reality conditions.
- Prove companion Theorem 1.3 on the joint law of the stable input and the solution fluctuations below the threshold. Identify the second, independent Gaussian heat response and its coefficient.

### Internal review of v0.1

- Record the [five reviews](REVIEW.md) and their limits in the [disclosure](README.md#ai-and-lean-disclosure).
- Give the cutoff argument for the full stochastic integral and justify the joint limit for unbounded countable sets of observation times.
- Clarify the vanishing-scale hypothesis for escape. Use the two-insertion formula in the convex lower bound and justify removal of the lower cutoff.
- Distinguish the bounded-kernel rate from noise convergence on $L^1\cap L^2$. Separate the positive-test and signed-test Lean results.
- Move the joint noise specialization into the library. Check the defining modules of the declarations linked from the coverage table and add reproducible finite checks.

### Follow-up corrections to v0.1

- Quantify the Poisson law and kernel after the index in both bridge estimates. State the uniform constants and the choice of approximation in `Ordered.uniform_bridge_estimate`. Add type checks and a proof that the assumptions can be satisfied at each index.
- Give the absolute contraction in (8.8) and its Lean proof, `Sharp.Expansion.absolute_contraction_square`. Use it for the two mixed terms in the characteristic function.
- Specify the positive-variance hypothesis for the sharp rate and the dependence of the noise on the index. Give the weighted estimate for Lemma 5.1 and the integrable form of Prékopa's argument in Lemma 8.1.
- Distinguish repeated module entries from distinct Lean names in the verification report. Add finite tests for cancellation and the weighted square identity.
