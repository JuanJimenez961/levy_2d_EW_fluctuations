# Local verification of v0.1

The [review](../REVIEW.md) concerns the two papers and their correspondence with the Lean 4.36.0 library. The mathematical review, compilation of the Lean sources, inspection of saved output and kernel replay have different scopes. The instructions below identify which step checks each claim.

| Check | Local result |
| --- | --- |
| Build | 768 project modules including the umbrella. Project files produced module-system warnings. Some dependencies also emitted linter warnings. |
| [Selected declarations](axioms.txt) | 235 distinct axiom reports and their defining modules, with full types printed for selected declarations. |
| [All declarations](all-axioms.txt) | The module lists contain 11,061 entries, including 8,592 theorem entries. Counting each name once gives 11,017 declarations and 8,548 theorems, including 172 private theorems. Repeated listings of 33 generated names account for the 44 extra entries. No local axiom and no dependency on axioms beyond propext, Classical.choice and Quot.sound. |
| Kernel replay | The corrected library and its imports passed `LEAN_NUM_THREADS=1 lake --no-cache env leanchecker --verbose --fresh NonlinearEW`. The final build used a fresh directory for the project and reused the local dependencies described below. |
| Papers | pdfLaTeX with latexmk. No unresolved references or citations. All 28 marginal marks and their return links passed the PDF check. |
| [Finite checks](review_checks.py) | 4,774 configurations, 1,188 two-frequency calculations, 225 weighted displacement calculations, the signed cancellation example and the coefficient at g = 2. These checks are separate from the proofs. |

The [coverage table](COVERAGE.md) records ten marks in the main paper and eighteen in the companion. These include 19 numbered statements and nine separately marked displays. Each appendix states the formulation covered. One result may require several Lean declarations. Even a successful replay cannot check a prose argument or decide whether the formalization captures its intended meaning.

## What changed in Proposition 4.3?

In the original version, fixing the law and Poisson kernel before taking $\tau$ small made the hypotheses vacuous. The [review](../REVIEW.md#the-order-of-quantifiers-in-proposition-43) explains the defect. Only the types of `Ordered.uniform_bridge_power` and `Ordered.bridge_prop` changed among the previous 11,015 declarations in the comparison of elaborated type fingerprints. Both statements now allow the noise to vary with $\alpha$. The printed types of the previous 233 selected declarations gave the same result. Neither old statement had downstream users in the imported project. The field proof uses `Ordered.proposition_power`.

The library adds `Ordered.uniform_bridge_estimate`, which gives the common constants and the order of choices in the approximation, and `Sharp.Expansion.absolute_contraction_square`, which controls the integral with absolute values in (8.8). The former fixes the admissible approximation before the law and endpoints. The latter covers the estimate used for signed tests.

The final [audit examples](../lean/Audit.lean) check the three uniform types, construct the scaling parameters and a Poisson law, then apply the bounds on one law at each index. Four tests on a separate copy tried the old statements, constants chosen after $\tau$ and an approximation chosen after the noise and endpoints. All four failed at the intended type checks. A search of elaborated types found the two original instances of a fixed law and kernel inside an eventual condition with varying intensity, and none after revision. The search tests this syntactic pattern only. It does not unfold arbitrary definitions or decide whether every hypothesis is satisfiable.

## Which sources were used?

The build used local Lake path overrides for cached packages. These overrides are excluded from the distributed manifest. The mathlib checkout and its eight supporting repositories matched their pinned revisions and had no changes to tracked Lean sources. The [Lévy integration](https://github.com/JuanJimenez961/levy-integration-lean/tree/4273fef6637568a8d661c60d1fea1f27ef5ed4de) files came from a local archive of the pinned Git commit. Eight [Gaussian modules](../lean/NonlinearEW/Source/README.md) beyond that revision are included in this package and have their own origin hashes.

For [StablePAM](https://github.com/JuanJimenez961/stablePAM-lean/tree/2869ddcdb821634f435cc014be8bed6bbe61d618), the local archive had no Git metadata. Its files matched the recorded hashes. This run could not independently confirm that the archive exactly matches the remote revision. A first installation over the network remains untested.

The [dependency hashes](dependencies.sha256) identify 326 StablePAM and 118 Lévy integration files. They include library sources, root modules, toolchain files and Lake configuration. After downloading the dependencies to the standard Lake paths, compare those files from the project root.

~~~sh
(cd lean/.lake/packages && shasum -a 256 -c ../../../verification/dependencies.sha256)
~~~

## Repeating the checks

The [root guide](../README.md#reproduce-the-checks) gives the build commands. Before rebuilding the PDFs, run **shasum -a 256 -c verification/SHA256SUMS** from the project root to check the distributed files. A new PDF build may change metadata.

- **make check** runs [check.py](check.py) against local sources and saved output. It checks the import inventory, selected axiom lists, declaration counts, the order of the quantifiers in three saved bridge statements, eight Gaussian source digests, and correspondence of the marked labels and statuses with the index. It compares the full names and defining modules recorded by Lean with the linked files. It does not run Lean, download or hash dependencies, or check that a linked declaration proves the wording of a row.
- **make audit** builds the library and runs [Audit.lean](../lean/Audit.lean) and [AllAxioms.lean](../lean/AllAxioms.lean). The first prints selected types, axioms and defining modules, and checks the examples for Proposition 4.3. The second checks every declaration imported from the project, including private theorems. The two reporting scripts themselves are outside the library.
- **make replay** runs Lean's own checker in a fresh kernel environment on the library and its imports. It uses the same Lean implementation as the build.
- **python3 verification/check_pdfs.py** requires pypdf. It checks the result numbers, named destinations, placement of the left-margin links and the return links. After typesetting, it also compares the labels with the LaTeX auxiliary files.
- **python3 verification/review_checks.py** uses the Python standard library. The checks are deterministic and can run without Lean or LaTeX.

To compare freshly printed reports with the saved files, run these commands in Bash or zsh after building the library. Both comparisons should produce no differences.

~~~sh
(
  set -eo pipefail
  cd lean
  lake env lean Audit.lean | diff -u ../verification/axioms.txt -
  lake env lean AllAxioms.lean | diff -u ../verification/all-axioms.txt -
)
~~~
