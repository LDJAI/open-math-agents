#!/usr/bin/env bash
set -euo pipefail
research=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp -R "$research/lean/." "$build/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for module in OMAStatements/S_oeis_a123365 CubeCounts NewResults Density Thirteen Box MixedBounds AllBaseBounds ExponentBox Relative SpecialPairs Cancellation FivePairs SmallCheck SmallSound SmallRange ThreePrimeCases Spacing; do
  lean -j2 -o "$module.olean" "$module.lean"
done
