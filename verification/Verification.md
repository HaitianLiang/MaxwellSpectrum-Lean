# Verification of Supplement S1

The library comprises 652 modules with 58,828 lines of Lean source.
There are four additional verification files, including the acceptance
test. The toolchain is Lean 4.19.0 with the external dependencies in
[the manifest](../lake-manifest.json). See [verify.sh](../verify.sh)
for a reproduction from source.

## Build and statements

[Build.log](Build.log) and [Update.log](Update.log) record the base
build and updates. All 634 base modules are unchanged. Their compiled
artifacts were reused for an incremental build of the 18 added modules
recorded in [Extensions.log](Extensions.log). A further Lake build and
a static scan covering 656 files passed, as recorded in
[Hygiene.log](Hygiene.log). [Main.txt](Main.txt) is the output of the
new [acceptance test](Acceptance.lean), including all three entry points.
[Statements.txt](Statements.txt) includes the additional signatures.

[Declarations.tsv](Declarations.tsv) indexes 3,149 theorems, 1,188
definitions, 54 structures, 43 abbreviations and 30 instances.
[Axioms.log](Axioms.log) retains the reports for the 4,338 unchanged
declarations and appends the 126 new reports. The script regenerates
the complete list. The replay separately checks the transitive axiom
union for the whole library in a single environment.

## Kernel replay

[Replay.lean](../Replay.lean) imports the external dependencies and
replays the project with Lean's replay interface. The check covers
7,238 logical constants. Eight duplicate internal theorem copies were
compared by name, universe parameters, type, proof and declaration
metadata before deduplication. The 984 compiler declarations outside
the logical replay are identified in [Replay.log](Replay.log).
All 4,464 indexed names are present in the replay. The only reported
transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

The three dependency traversals follow both types and proof terms.
Counts include the target itself.

| Entry point | Reachable project constants | Indexed names | Modules |
| --- | ---: | ---: | ---: |
| [Theorem 1.1](MainDependencies.tsv) | 2,631 | 1,872 | 307 |
| [Theorem 3.1](AngularDependencies.tsv) | 281 | 181 | 39 |
| [Corollary 8.1](SignalDependencies.tsv) | 2,748 | 1,932 | 314 |

The pinned proof traversal also checks the presence of the endpoint,
exterior, closability and spectral results and the absence of the
older conditional route through `PulseHorizontal`, `PulseIntegration`
and `pulse_horizontal_to_spectrum`. The dependency tables are extracted
from the three blocks of the replay log in order of declaration.

The trust boundary includes the Lean kernel, the toolchain and the
imported dependencies. This replay uses Lean's own kernel. The formal
statements and their intended mathematical interpretations are described
in the [proof guide](../PROOF-GUIDE.md).
