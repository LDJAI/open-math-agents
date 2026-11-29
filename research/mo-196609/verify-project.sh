#!/usr/bin/env bash
# Run with "lake env bash verify-project.sh" after downloading the Mathlib cache.
set -euo pipefail
out_dir="$(mktemp -d)"
trap 'rm -rf "$out_dir"' EXIT
export LEAN_PATH="$out_dir${LEAN_PATH:+:$LEAN_PATH}"
modules=(SixSquare A2Bounds A2Core A2Band{1..8} A2Fixed A2Gap A2Result A2Rickert A2Families GeneralWindow GeneralResult FixedFirst)
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  lean -j1 -o "$out_dir/$mod.olean" "$mod.lean"
done
lean -j1 Audit.lean
