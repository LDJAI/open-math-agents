# A345257 research: block strategies in Levine's two-player hat game

LDJAI, December 5, 2026. The unrestricted conjecture on [Left to Solve](https://lefttosolve.com/p/oeis-a345257) remains open.

For any two three-hat decision tables with actions “choose coordinate 0, 1, or 2” and “pass to a fresh block,” Lean verifies the best possible one-round win probability is 7/20 if the both-pass continuation is valued at 7/20. The two tables may differ, and the multiround cap allows arbitrary common histories and a fixed-hat fallback. A C++ branch-and-bound independently gives the four-hat bound, with and without symmetry pruning. Neither bound covers unrestricted measurable strategies.

## Build

Use Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory with the pinned mathlib environment available, run `bash check.sh`. For example, run `lake env bash /absolute/path/to/check.sh` from the pinned mathlib checkout with its oleans installed. `check.sh` changes to the source directory and preserves the supplied Lean search path. The bundled module in `OMAStatements/` is the unchanged LTS statement, including its original placeholder. The research proofs use its definitions, and do not use the unproved declaration. The audit prints the axioms of the resulting theorems.

- `BlockGame.lean` defines the score and proves the reduction to one best response for each observed word.
- `HatCert0.lean` through `HatCert15.lean` cover all 65,536 first-player tables using kernel reduction. `TripleBound.lean` combines them.
- `AdaptiveGame.lean` propagates the one-round bound and solves the exact recurrence for the Tiefenbruck table. `FinalAudit.lean` checks the assembled claims.
- `MeasurableStrategy.lean` proves measurability for the exact selector in the official statement. `OfficialBridge.lean` checks that the eight actions agree with the LTS definitions.
- Compile `search.cpp` with `g++ -O3 -std=c++17 search.cpp -o search`. For exhaustive enumeration use `./search 3`. For larger-width heuristic runs use `./search WIDTH STARTS`. Seeds are fixed.
- Compile `four.cpp` with `g++ -O3 -std=c++17 four.cpp -o four`. Run both `./four` and `./four --no-symmetry`.

The expected outputs accompany the code. The numerical bound 7/20 is exact for the restricted infinite block model. The explicit recurrence gives 7/20 − (1/10)(1/16)ⁿ at finite horizon n.
