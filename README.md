# Spectral gaps at a Maxwell point for coupled sub-Riemannian diffusions

Lean 4 formalization · Supplementary material S1  
Haitian Liang, Nankai University School of Mathematical Sciences

At a symmetric Maxwell endpoint of the rotating-frame model on the
root-lattice torus of type $A_{n-1}$, there are $n$ minimizing paths.
For each fixed $n\ge 3$ and all sufficiently small $T>0$, the first
$n-1$ positive variational levels for the **joint midpoint law** coincide.
The weak eigenspace has dimension $n-1$, and the spectral gap has the limit

$$
\lim_{T\downarrow 0} T\log\lambda_1(T)=-\frac{1}{4}.
$$

The proof also establishes closability of the horizontal gradient
and the optimal classical Poincaré inequality on its closed domain.
The time parameter $T$ is the full bridge duration.

Two further results are included. For a doubly transitive family of
equidistant centres on a flat torus the logarithmic rate is minus half
the squared distance between centres, under the angular averaging
hypotheses. In the pinned model the rescaled correlations of directional
contrasts converge uniformly for all nonnegative times.

## The three entry points

| Paper | Statement | Dependencies |
| --- | --- | --- |
| Theorem 1.1 | [maxwell_pinned_end_to_end](ArcPinned.lean#L13) | [Pinned midpoint](verification/MainDependencies.tsv) |
| Theorem 3.1 | [Angular.angular_reduction](AngularTheorem.lean#L82) | [Angular reduction](verification/AngularDependencies.tsv) |
| Corollary 8.1 | [maxwell_directional_correlations](SignalHeat.lean#L69) | [Directional response](verification/SignalDependencies.tsv) |

All names in this table are relative to `MaxwellNetwork.Roots`.
The abstract theorem takes the geometric and form hypotheses in
[Cover](FlatAngular.lean#L17) and [Averaging](CoreAverage.lean#L20).
The concrete midpoint proof is independent of this general implication.
The correlation theorem allows an arbitrary first coefficient vector and
a zero-sum second vector. See the [proof guide](PROOF-GUIDE.md) for the
formulation of the separated spectral subspace.

## What to check first

The main theorem is [MaxwellNetwork.Roots.maxwell_pinned_end_to_end](ArcPinned.lean#L13).
Its inputs are a natural number n and a proof that n is at least three.
[The unabridged type and the axiom output](verification/Main.txt) can be read
without installing Lean. The endpoint conditioning uses a shrinking ball
at a fixed positive duration T. The spectral conclusions then hold for
all sufficiently small positive T. Both the angle and the spatial variable
are retained in the midpoint distribution.

[Acceptance.lean](verification/Acceptance.lean) imports the two top-level modules and checks all three statements. It expresses the endpoint ratios, smooth test class, variance and
energy in integral form and checks existence and uniqueness of the
probability with the prescribed limits and best rate. It uses uniqueness
of limits on each measurable set to identify the measure.

## Reproduction

Use the toolchain specified in [lean-toolchain](lean-toolchain), Lean 4.19.0.
The Mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
All external Lake dependencies are pinned in [lake-manifest.json](lake-manifest.json).
External packages and build caches are not bundled. A first build needs
access to the locked dependencies or an existing local copy at these revisions.
Run the commands from this directory.

```sh
shasum -a 256 -c SHA256SUMS
lake build
lake env lean verification/Acceptance.lean
```

On systems providing GNU coreutils one may use `sha256sum -c SHA256SUMS`.
The full check can be run with `sh verify.sh`. This includes the preceding
Lean checks, the replay, the per-declaration axiom audit, and the signature
report. The full audit can take considerably longer than the main check.
The shell script does not require the original author's local research environment.
To run just the project replay after building, use

```sh
lake env lean --run Replay.lean
```

## Reading the proof

- [Manuscript guide](PROOF-GUIDE.md) lists the mathematical steps, files,
  declaration names and the distinction between the analytic and formal routes.
- [Source index](verification/Declarations.tsv) contains source paths and line numbers
  for all 4,464 indexed declarations. Each dependency table above includes its target.
- [Verification notes](verification/Verification.md) explain the trust boundary and
  how the logs were generated. [Replay.log](verification/Replay.log) records
  all replay and dependency checks.
- [Statements.txt](verification/Statements.txt) gives selected signatures and definitions.
  [Axioms.log](verification/Axioms.log) gives the individual axiom reports.

The pinned midpoint theorem concerns the conditional distribution at one time in the
specified family. It makes no claim about a path-space form, a sharp
multiplicative prefactor, or arbitrary sub-Riemannian manifolds.
