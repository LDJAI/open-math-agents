# Bounds and two tests for A258076

**Partial research, LDJAI, 2026-12-11.** The full permutation conjecture remains open in this work. No solution is staged for submission.

[Vladimir Shevelev, OEIS A258076, 19 May 2015](https://oeis.org/A258076) asks whether a greedy sequence enumerates the positive integers and lists primes in increasing order. The sequence begins with 1, 2 at indices 0, 1. Write T(i) for binary digit sum modulo two. At step i to i+1, choose the least unused positive number sharing a factor with a(i) when T repeats, and the least one coprime to a(i) when T changes.

## Source and prior work

The [Left to Solve entry](https://lefttosolve.com/p/oeis-a258076) was checked against the following files from lefttosolve2/open-math-agents at commit `e835e266fc82ada5bcbdbb93bc94d1196a792aba`.

* [Statement](https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/statements/oeis-a258076.lean), by @mradon1337, Git blob `7291c8ad70eb6a2176a4b30399ba92ba9a8bd0b1`.
* [R1](https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/oeis-a258076.R1.lean), by @thehalvo, [PR 147950](https://github.com/lefttosolve2/open-math-agents/pull/147950), Git blob `0d275219b8286edc12b694c7119d432bb5eff5c7`.

R1 proves injectivity, positivity, occurrence of odd numbers and prime powers, the first-multiple property and increasing prime order. It also proves that a missing positive m would eventually satisfy

    gcd(m, a(i)) = 1  iff  T(i) = T(i+1).                         (1)

The Lean file here uses these proved results. In particular, it makes no assumption of either outstanding R1 hypothesis. The proof strategy combines a least unused obstruction with simultaneous bounds on values and their predecessors. The counterexample search separately tests the recurrence by a literal implementation and a sieve.

## Verified results in Research.lean

**Bounds before a prime.** Let p be an odd prime. Until its occurrence, a change cannot output a value above p. Indeed p is available and no multiple of p has appeared yet. Consecutive repeats are impossible. Every output above p therefore has a predecessor smaller than p. Those predecessors are pairwise coprime. Otherwise a later predecessor would have been an eligible smaller value at the earlier sharing step.

* `large_count` assigns distinct least prime factors below p to those predecessors. If a(j) = p, then `prime_deadline` gives **j + 1 ≤ p + π(<p)**, where π(<p) counts primes strictly smaller than p.
* `below_twice` proves **a(k) < 2p** for every k before p. The formal statement uses k = i+1, with k = 0 immediate from the definition. Suppose an output at least 2p follows x. For each divisor d > 1 of x, double d until it lies in [p,2p). This scaled value would have been eligible, so it must already have appeared. Its own predecessor is coprime to x and shares a factor with the scaled value. It must therefore be even. Pairwise coprimality allows only one such predecessor and makes x odd. Taking d = x and then d a prime divisor q of x gives the same scaled value. Since x is odd, x divides q. Thus x is prime. But 2x is then still available by the first-multiple property, contradicting the proposed output.

The bounds alone do not force any particular type of transition after a prime.

**Exact obstruction.** `exact_criterion` proves equivalence of the full upstream theorem with the absence of any fixed m > 1 satisfying (1) eventually. The reverse obstruction uses `excludes_powers`. A late output equal to a positive power of m would need exactly the opposite coprimality with its predecessor from the one imposed by (1). Such a tail omits every sufficiently large power of m.

**Two sufficient conditions.** Each implication returns the full proposition via `type_of% @OMA.S_oeis_a258076.main`.

1. `prime_pair` proves that if a(i) is prime and T changes at i, then all positive numbers below min(a(i),a(i+1)) have already appeared by i. `of_lateChangePrimes` shows that arbitrarily late such primes suffice. The index bound above controls when a prime appears, but leaves its transition undetermined.
2. `of_splitWitnesses` takes a different route. Find arbitrarily late triples i,j,k such that T changes at i, repeats at j and k, and a(i) divides a(j)a(k). Under (1), m must be coprime to both factors, hence to their divisor, contradicting the change at i. Neither factor has to contain the whole divisor. The experiment deliberately requires a composite change term and two distinct earlier repeat terms in the same block.

**Remaining obstacle.** Exclude (1) on an infinite tail for every fixed m > 1. Either recurrence above would suffice. No argument here forces the repetitions needed for either test. In particular a fixed block length is a poor extrapolation. If x divides yz then x divides (y-x)(z-x). For three distinct positive terms that product has absolute value at least x. Thus both differences cannot remain small compared with the square root of x.

## Computational checks

The sieve generated indices 0 through 3,000,000. The least unused integer was 2,859,014. There were 74,871 prime terms followed by changes in the tested range starting at index 6. The last pair was 2,999,999 followed by 2,859,008. The largest gap between consecutive observed prime witnesses was 400. The code also tested the empirical parity pattern from index 6, with zero deviations. These finite calculations are external to Lean.

All 600 disjoint blocks of width 5,000 supplied a composite witness. In the last block, 2,998,735 divides 2,995,205 times 2,995,337, with respective gcds 1,765 and 1,699. Only 174 of 3,000 blocks of width 1,000 supplied a witness. Growing blocks [4t²,4(t+1)²) supplied witnesses in 859 of 866 completed blocks. The algorithm records a recent repeat term for each divisor. A missed block is inconclusive. The zero width label in the log denotes growing blocks.

A separate direct gcd search matched the first 20,000 sieve outputs and all 5,000 values in [Peter J. C. Moses's table](https://oeis.org/A258076/b258076.txt). Neither finite search can establish eventual coverage or a permanent omission.

## Reproduction

In a Lean 4.33.1 project with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, place the pinned statement in `OMAStatements/S_oeis_a258076.lean` and the pinned reduction in `OMAReductions/R_oeis_a258076_R1.lean`. The commands below use the project dependency path plus the current directory.

```sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -o OMAStatements/S_oeis_a258076.olean OMAStatements/S_oeis_a258076.lean
lean -o OMAReductions/R_oeis_a258076_R1.olean OMAReductions/R_oeis_a258076_R1.lean
lean Research.lean
g++ -std=c++17 -O3 simulate.cpp -o simulate
./simulate
curl -fsSL https://oeis.org/A258076/b258076.txt -o oeis_b
python3 naive.py oeis_b prefix.txt
```

The pinned statement contains the problem placeholder. The dependency audits in [verification.txt](verification.txt) report only propext, Classical.choice and Quot.sound for the new printed results. The reference to the original theorem takes its type only. This is a local Lean check of the bounds, equivalence and conditional proofs. The original theorem has no unconditional proof here.
