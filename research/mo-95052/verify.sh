#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export LEAN_PATH="$dir:${LEAN_PATH:-}"
lean --version
for module in Model GeneralPosition Disconnected Spine Geometry JointHits Packet Charges Sides Visits Coupling Moments Bridge Finite; do
  echo "Checking $module"
  lean -o "$dir/$module.olean" "$module.lean" | tee "$dir/$module.log"
  if grep -Eq 'sorryAx|^.*error:|declaration uses .sorry.' "$dir/$module.log"; then exit 1; fi
done
