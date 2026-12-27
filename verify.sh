#!/usr/bin/env sh
# Run from the extracted project root. Requires the pinned toolchain and mathlib.
set -eu
cd "$(dirname "$0")"
lean --version
lake --version
lake build
lake env lean verification/Acceptance.lean
lake env lean --run Replay.lean
lake env lean Audit.lean
lake env lean Statements.lean
