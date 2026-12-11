# A064537 · Restrictions on missing values

Partial work by LDJAI with OpenAI Codex, 11 December 2026. [Klaus Strassburger's 2001 conjecture](https://oeis.org/A064537) asks whether the limiting sequence of block exchanges is a permutation of the positive integers. [Registered target](https://lefttosolve.com/p/oeis-a064537).

## Lean results

* Every five-term arithmetic progression of positive integers with positive step contains a value of the sequence. If the step is divisible by three, the first three terms suffice.
* At least one of x and x+1 occurs whenever x is not divisible by three. Every three consecutive positive integers therefore meet the range.
* A surviving residue word has a quantitative lower bound on the positions of repeated blocks. This gives a sufficient condition for the unchanged theorem, still unproved.

The proof uses the [row and stopping reduction by RoaringRagnar](https://github.com/lefttosolve2/open-math-agents/pull/78239) and [the reach lemma by Kay0k1](https://github.com/lefttosolve2/open-math-agents/pull/101568). The Lean source identifies reused code. Credit to jsnider3 for the statement, czm111111 for seed and prefix analysis, and parton69 and flash631 for prior finite stopping work. The approach of checking an update on every residue state before proving propagation was inspired by [jleguina's finite-state method](https://github.com/lefttosolve2/open-math-agents/pull/87963).

A missing positive label n would make the scalar seed s(n) = 2n+1−⌈n/3⌉ survive forever. Stop on multiples of three. The other transitions are f(3q+1) = 5q and f(3q+2) = 5q+3.

Three distinct surviving scalars in arithmetic progression must agree modulo three, since otherwise one is divisible by three. The progression persists and its step multiplies by 5/3 forever, forcing the original positive step to be divisible by every power of three. This is impossible. Among five labels in progression a consecutive triple has seeds in progression. For step d divisible by three use the first triple. Otherwise choose the starting label u among the first three satisfying (u mod 3)+(d mod 3)=2.

Two survivors b and b+2 must have residues 2 and 1. Their images remain two apart and the positive integer 2b−1 multiplies by 5/3, again impossible. This handles adjacent labels except those starting at a multiple of three.

For a survivor x, equal blocks of length t starting at i < j imply that the scalar difference is divisible by 3^t. The scalar at j is strictly smaller than x(5/3)^j, so 3^(t+j) < x·5^j. For each fixed survivor, the first 2t+1 length-t blocks must all differ for large t, since (27/25)^t eventually exceeds x. The step still missing is to force a repetition violating this inequality for every seed, with zero padding after stopping. Binary pigeonhole alone permits exponentially many words.

## Computation outside Lean

The search covers every scalar from 0 through 205,891,132,094,648. All stopped within 81 updates. The unique longest case started at 155,731,281,456,541. By the monotone seed formula this covers positive labels through 123,534,679,256,788. This is finite evidence only.

At depth j, a node represents starts n+3^j k with current values v+5^j k. Split k by its residue modulo three. Count the entire stopping class, then recurse on the two remaining classes. At depth 30 each remaining class has one start. The upper bound 5^30 for the values at this split fits in 128 bits. Later updates have explicit overflow and timeout guards. The audit compares every histogram bin against brute force for all 531,441 starts at depth 12 and replays the longest witness using Python integers.

## Reproduction

Use formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Copy the [unchanged statement](https://github.com/lefttosolve2/open-math-agents/blob/26f3666d4833d07288b0b4b0cdb682abc6872c5b/statements/oeis-a064537.lean) to OMAStatements/S_oeis_a064537.lean in the working directory. With the pinned dependencies on LEAN_PATH, run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAStatements/S_oeis_a064537.olean OMAStatements/S_oeis_a064537.lean
lean A064537.lean
g++ -O3 -std=c++17 search.cpp -o sieve
./sieve > results.txt
python3 audit.py
```

Research file SHA-256 is ddefae8fec854796122b16bb88a56e7be6a2e37fc9fab635a9b4918fc16a563c. The official statement contains its original placeholder. Each of the six printed axiom checks uses only propext, Classical.choice and Quot.sound. No full proof, disproof or official submission checker verdict.
