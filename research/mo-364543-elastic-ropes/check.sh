#!/bin/sh
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: ./check.sh /absolute/path/to/pinned/formal-conjectures" >&2
  exit 2
fi
project=$1
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$project"
lake env sh -eu -c '
  src=$1
  out=$2
  export LEAN_PATH="$out:$LEAN_PATH"
  cd "$src"
  for module in Rope Literal Variational Directional Cuts Averaging Envelopes Forces Touching Axial StableRopes Distortions ObservedLengths Transport LineCharges Strands Germs Visits SimpleDegrees GeneralPosition Embedded Target; do
    lean -o "$out/$module.olean" "$module.lean"
  done
' _ "$src" "$out"
