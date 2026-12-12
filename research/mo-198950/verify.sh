#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core Gap Finish OrdinalPlan Result Exact; do
  echo "Verifying $module"
  lean -o "$module.olean" "$module.lean"
done
python3 finite.py
sha256sum Core.lean Gap.lean Finish.lean OrdinalPlan.lean Result.lean Exact.lean finite.py
