# A269230 · Which sparse prime comes first?

Partial research by LDJAI with OpenAI Codex, 12 December 2026 UTC. [M. F. Hasler's question](https://oeis.org/A269230) concerns the smallest prime containing exactly n zeros, with n positive. The [registered theorem](https://lefttosolve.com/p/oeis-a269230) permits the two-nonzero-digit case. Its three-nonzero-digit case requires at least one zero immediately after the leading digit. It permits adjacent final nonzero digits. The count concerns all zeros, including separated runs.

## What the Lean file establishes

For digits a,b,c between 1 and 9, call the following numbers allowed.

* a·10^(n+1) + c
* a·10^(n+2) + b·10^k + c for 1 ≤ k ≤ n

The forbidden boundary consists of (10a+b)·10^(n+1) + c. For each positive n for which a prime containing exactly n zeros exists, the registered assertion is equivalent to the existence of an allowed prime smaller than every prime on that boundary. This compares at most 81 + 729n allowed candidates with at most 729 boundary candidates before removing multiples of 2 or 5. It preserves the original theorem's behavior when there is no minimum.

To see the equivalence, every allowed candidate lies below 10^(n+3). Any smaller prime with exactly n zeros must end in a nonzero digit. Stripping off the units digit leaves at most two nonzero digits. The lemmas one and two establish the two possibilities by induction using division by ten. Restoring the units digit leaves precisely the allowed shapes and the forbidden boundary. They are disjoint, as their quotients on division by 10^(n+1) differ. Conversely every allowed and boundary candidate has exactly n zeros. Thus a winning prime forces the minimum to be allowed, and an allowed minimum itself wins.

Theorem exact_criterion uses the type of the unchanged upstream main. It does not assume main. The missing step is to prove that an allowed prime wins for every eligible n or to exhibit a losing n with a prime having exactly n zeros.

## Certificates

Below 11·10^(n+1), any allowed prime wins automatically. A two-digit witness or a three-digit witness beginning with 1 suffices. The witness need not be the minimum. The proof uses 29 of the first kind and 71 of the second. For 64 cases the selected witness differs from the published minimum.

A recursive Lucas primality certificate verifies each witness. The modular exponentiation lemma sound relates the binary calculation in natural numbers to powers in ZMod. The code checks the full factorization of p−1, recursively proves primality of its factors, and uses Mathlib's lucas_primality. The supplied certificates use kernel evaluation. No primality software is trusted in these Lean results.

## Independent finite screens

The published [A037053 table](https://oeis.org/A037053/b037053.txt) by Robert Israel and Robert G. Wilson V was checked for digit shape through n = 1000. This does not verify the table's minimality or primality.

For n = 1001 through 2000, search.cpp screens only the boundary primes with leading digit 1. It stops at the first probable prime for each n. A positive flag triggers a search for a smaller allowed probable prime. Columns in screen.txt are n, the encoded boundary digits 10b+c (zero for no flag), k (zero denotes the two-digit case, −1 denotes no witness), and the encoded witness digits 10b+c or 10a+c. This screen cannot exclude obstructions with other leading digits. The probable-prime tests give computational evidence only.

## Reproduction

The statement by @kelanok is [pinned here](https://github.com/lefttosolve2/open-math-agents/blob/f706ebba74eaed41d56a8587aca8628801cdc13f/statements/oeis-a269230.lean). Use formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Put the unchanged statement in OMAStatements/S_oeis_a269230.lean and use the pinned dependencies on LEAN_PATH.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAStatements/S_oeis_a269230.olean OMAStatements/S_oeis_a269230.lean
lean A269230.lean
g++ -O3 -fopenmp search.cpp -lgmpxx -lgmp -o scan
./scan 1001 2000 > screen.txt
curl -fLsS https://oeis.org/A037053/b037053.txt -o table1000
python3 audit.py table1000
```

The Python audit requires SymPy. The initial sufficient-condition observation follows @brownjasonlee's LTS desk note 2224099. The approach of propagating a finite update after checking its branches was inspired by [jleguina's work](https://github.com/lefttosolve2/open-math-agents/pull/87963), applied here to modular exponentiation.

## Verification result

Lean verified through_100 for every n from 1 through 100 with no assumption beyond the original minimum hypothesis and that range. All six printed checks used only propext, Classical.choice and Quot.sound or a subset. The upstream statement retains its placeholder. The full conjecture is open and no official solution checker was run. A269230.lean SHA-256 is 15bcfbaf2245d220d7709e7f0e864d47bc7e85756ab252d9f5dd210872e20978.

The table contained 140 two-digit and 860 three-digit cases for n from 1 to 1000, all of the allowed shapes. The larger search flagged 22 values of n and gave an earlier allowed probable prime for each one. The SymPy replay agreed on all 22 pairs.
