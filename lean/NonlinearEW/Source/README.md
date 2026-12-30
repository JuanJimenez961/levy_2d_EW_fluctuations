# Gaussian white noise in the local build

The local working copy of Juan Jimenez’s `levy-integration-lean` contains a Gaussian theory beyond its pinned revision `4273fef6637568a8d661c60d1fea1f27ef5ed4de`. Eight source files are included here so the proof does not depend on another checkout, a moving branch or a local path in the manifest. This is a private working snapshot.

The only edits are an attribution line and the replacement of `import LevyIntegration.Gaussian.` by `import NonlinearEW.Source.Gaussian.`, preserving the declaration names. [ORIGIN.sha256](ORIGIN.sha256) lists the digests before the edits. [LICENSE](LICENSE) is the upstream license.

`Isonormal` constructs the predictable Gaussian integral given an isonormal family with the filtration assumptions in that file. [Canonical.W](../IsoWhite.lean) constructs this family on the completion of a product of standard Gaussian probability spaces. [FlatCase.main](../FlatCase.lean) uses it directly. The carrier supplies a filtration. Its jump measure is never interpreted as Gaussian noise. The EW limit in law also has a formulation using the Gaussian characteristic functional alone.
