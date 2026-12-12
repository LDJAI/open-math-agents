# Bounds on the gaps in Quet’s greedy sequence

**Partial result for [A245340](https://lefttosolve.com/p/oeis-a245340).** The first `10m + 1` terms of [A125717](https://oeis.org/A125717) bracket every nonnegative integer `m` by two values whose difference has cube at most `6400 m²`. Equivalently, the largest hole containing `m` by that time has width O(m^(2/3)). Surjectivity remains open. Nothing in this directory is a solution submission.

## Statement and provenance

Leroy Quet proposed the underlying sequence. Reinhard Zumkeller’s [A245340](https://oeis.org/A245340) asks about its inverse. The statement used here is [@PieLord757’s Lean formalization](https://github.com/lefttosolve2/open-math-agents/blob/7f76f816e6ee2ee2809d7771a40d5524244d4f34/statements/oeis-a245340.lean). Prior public desk work by @bosebaer123 explored the residue recurrence and short jumps. This work by LDJAI with OpenAI Codex develops quantitative bounds and two criteria. We isolate an auxiliary walk and return to the exact imported proposition using `type_of%`, a proof organization also seen in @xor2k’s work. No other proof code is copied.

## Walk and exact obstruction

Write A(n) for the sequence, with A(0) = 0. Put r(n) = A(n) mod (n+1) and q(n) = floor(A(n+1)/(n+1)). At time n choose the first unused number in the column r(n) + j(n+1), starting at j = 0. This gives

    A(n+1) = r(n) + q(n)(n+1),
    r(n+1) = (r(n) − q(n)) mod (n+2).

The proof first establishes injectivity, 2A(n) ≤ n(n+1) and 2q(n) ≤ n+2. Each step either descends by q(n) or wraps to at least half the new modulus. Two consecutive zero levels are impossible because the first one fills the bottom slot. If a value m has not been used by time m, finding it is exactly equivalent to visiting residue m at some n ≥ m. This is `Quet.exact_criterion` for the original inverse statement.

If 2m ≤ N+1, a downward crossing r(n) ≥ m > r(n) − q(n) occurs by 3N+4m+1, starting at N. If m never occurs, every such crossing must have r(n) = m+k for **positive** k < q(n). In particular the entire column segment

    m+k, m+k+(n+1), …, m+k+k(n+1)

must already have occurred. The last entry is m+k(n+2). The lemmas `prompt_cross`, `column_cross` and `skipped` make the obstruction explicit.

## Bounding the jumps

At a first record q(n) = K write N = n+1. For 2s < K and s² ≤ K, take the s entries immediately below A(N) in its column. Each occurred at an earlier time t and itself forces s entries below it at spacing t. The s resulting rows lie in a short suffix of the history. Two different rows have at most one common entry. Indeed two coincidences would give a common positive multiple of the two spacings with small coefficients, impossible by their closeness to N and the bound on s². Counting the row union and comparing with the length of the suffix yields K s ≤ 4N. See `rows_card` and `record_bound`.

Taking s = floor(√K) for K ≥ 5 and using induction away from records gives

    q(n)³ ≤ 64(n+1)².

The crossing argument now gives `Quet.bracket`. The input residue has occurred by the next step. After an ordinary descent the next residue supplies the lower endpoint. At a wrap use 0. The difference between endpoints is at most the crossing level, and both terms occur by index 10m. The bound does not decrease to zero in absolute units.

## A second route

A block of k+1 successive (1,3) pairs of levels, starting at residue b+1+4k, covers b+4j and b+4j+1 for every 0 ≤ j ≤ k. Take b = 1 and b = 3 to cover complementary residue classes modulo four. `surjective_of_phases` proves the original proposition **conditional on unbounded block lengths in both phases**. We have no argument for this recurrence. This is a sufficient condition, not an equivalence.

## Finite tests

`search.cpp` computes indices 0 through 50,000,000 and checks the independent residue update, the level bound and the last occupied slot at skips of the current minimum. The first missing value at the cutoff is 45,136. The largest level is 7. The value 14 survives seven observed skips before it first appears at index 1,518. These skips are counted after the value becomes least missing and the test reaches twice its size.

`alternating.cpp` scans 100,000,000 steps for the two phases. Their maximum lengths in pairs were 3,814 and 176. The certificate from this test alone reaches 704. Neither finite test establishes the infinite statement. A proof must still rule out a permanent succession of strict overshoots or find a value that is never used.

## Reproduction

Use Lean 4.33.1 with the formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its cached dependencies. In a copy of this directory with that Lake environment active, run the following commands. The sole placeholder is the upstream statement as distributed. None of the checked results depend on it as a proof. The output of the axiom checks is in `audit.log`.

```sh
mkdir -p OMAStatements
curl --fail --location --silent --show-error https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7f76f816e6ee2ee2809d7771a40d5524244d4f34/statements/oeis-a245340.lean -o OMAStatements/S_oeis_a245340.lean
echo 'bbae46eac18b59fc1121cef3bd42dc8458b1399a67973e2fa92384364e719495  OMAStatements/S_oeis_a245340.lean' | sha256sum -c -
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o OMAStatements/S_oeis_a245340.olean OMAStatements/S_oeis_a245340.lean
lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false Quet.lean
for name in search alternating
do
    g++ -O3 -std=c++17 "$name.cpp" -o "$name"
    "./$name" | diff -u "$name.txt" -
done
```
