# Verification of Supplement S1

The package contains 634 library modules (56,697 lines) and four verification
entry points, counting the separate acceptance test. The proof files and
Lake configuration are byte-identical to the checked development. The
publication package replaces working notes with this guide and omits
earlier versions of the expository paper.

## Recorded checks

The build used Lean 4.19.0, Lake 5.0.0-6caaee8 and the dependency versions
in [the manifest](../lake-manifest.json). The separate build directory
started with an empty project cache and reused the pinned external libraries.
[Build.log](Build.log) records the initial build of each project module.
While extending the library a private name collision arose during replay.
An explicit equality in ArcNode replaced the elaborator-generated proof.
[Update.log](Update.log) covers the rebuild of this module and its 33
dependants. The final replay includes the subsequent closability and
combined theorem modules. [Hygiene.log](Hygiene.log) records the static
check of 638 files and the build check. The source scan found no
placeholders, user-declared axioms or unsafe declarations.

The declarations index contains 3,061 theorems, 1,154 definitions, 51
structures, 42 abbreviations and 30 instances. In [Axioms.log](Axioms.log)
the 4,132 reports from the unchanged base modules were checked against
the previous release and the 206 new declarations were audited in the
final environment. The script runs the entire list in one environment.

## Replay and dependency checks

[Replay.lean](../Replay.lean) imports the external dependencies, reads
the project modules and replays 6,990 logical constants using the Lean
replay interface. Eight identical internally generated theorem copies were
compared by name, universe parameters, type, proof and declaration metadata
before deduplication. There are 925 nonlogical compiler declarations outside
the replay. They are listed in [Replay.log](Replay.log) and none is an
indexed public declaration. The replay checks coverage of all 4,338 indexed
declarations and computes their transitive axioms. Their union consists
of `propext`, `Classical.choice` and `Quot.sound`.

Starting from `MaxwellNetwork.Roots.maxwell_pinned_end_to_end`, the replay
traverses both types and proof terms. There are 2,631 reachable project
constants including the target, with 1,872 indexed declarations from 307
modules. The traversal requires the actual endpoint, exterior, closability
and spectral results. It rejects dependencies on `PulseHorizontal`,
`PulseIntegration` and `pulse_horizontal_to_spectrum`. These older
conditional statements remain part of the library.

The trusted basis includes the Lean kernel, the toolchain and the imported
dependencies. The replay was performed locally using Lean's own replay
interface. No external comparison system or independent peer review is
claimed. Read the expanded statement in [Main.txt](Main.txt) together with
[Acceptance.lean](Acceptance.lean) to check the mathematical scope.
