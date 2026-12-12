#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
pin=6ad749bd73a90bc40958caa05870b4e363569ced
base=https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$pin
# Run in the pinned Lean environment with mathlib already on LEAN_PATH.
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
mkdir -p OMAStatements
for id in 352920 352923; do
  curl -fsSL "$base/statements/oeis-a$id.lean" -o "S$id.original"
  case $id in
    352920) sha=4feb1da37f082c0c83734de18603921dbcac369f ;;
    352923) sha=64b1e605f98e05dd9690baa640bfa665069a874f ;;
  esac
  test "$(git hash-object "S$id.original")" = "$sha"
  file="OMAStatements/S_oeis_a$id"
  if [ "${FULL_IMPORT:-0}" = 1 ]; then
    cp "S$id.original" "$file.lean"
  else
    # Only the import line is replaced. The two original statement
    # placeholders are not dependencies of any result below.
    cat > "$file.lean" <<'EOF'
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Function
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TypeStar
EOF
    tail -n+2 "S$id.original" >> "$file.lean"
  fi
  lean -o "$file.olean" "$file.lean"
done
curl -fsSL "$base/reductions/oeis-a352923.R1.lean" -o Related.lean
test "$(git hash-object Related.lean)" = d081d2ffca8aa9a018797f1e4170bef00b555337
for module in Related Lattice Bound Residual Growth Prefix; do
  lean -o "$module.olean" "$module.lean"
done
python3 independent.py
sha256sum Lattice.lean Bound.lean Residual.lean Growth.lean Prefix.lean scan.cpp independent.py counts
