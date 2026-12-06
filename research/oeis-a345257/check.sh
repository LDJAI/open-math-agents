#!/usr/bin/env bash
# Run from inside the unzipped source directory, with the pinned Lean and
# mathlib oleans on PATH and LEAN_PATH respectively.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$PWD"
lean -j1 -o OMAStatements/S_oeis_a345257.olean OMAStatements/S_oeis_a345257.lean
lean -j1 -o BlockGame.olean BlockGame.lean
lean -j1 -o AdaptiveGame.olean AdaptiveGame.lean
for i in $(seq 0 15); do lean -j1 -o "HatCert$i.olean" "HatCert$i.lean"; done
lean -j1 -o TripleBound.olean TripleBound.lean
lean -j1 -o MeasurableStrategy.olean MeasurableStrategy.lean
lean -j1 -o OfficialBridge.olean OfficialBridge.lean
lean -j1 -o FinalAudit.olean FinalAudit.lean
