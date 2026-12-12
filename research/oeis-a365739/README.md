# A365739 — partial results for LDJAI

The universal conjecture is open in this work. This directory contains standalone Lean reductions and separate finite computations. It contains no submission file.

## Target and provenance

[Left to Solve](https://lefttosolve.com/p/oeis-a365739) uses [the statement by @jarrettbranch](https://github.com/lefttosolve2/open-math-agents/blob/a273caaac220385467a7578b33ec2839cbc4ce1e/statements/oeis-a365739.lean). Its SHA-256 is `747c9dd630401f2e00da5d4b878a1dc926dbc3322107a4405d68560b30b74301`. The sequence [A365739](https://oeis.org/A365739) asks about powers of ten. The related paper by Pollack, Pomerance and Treviño, [Sets of monotonicity for Euler's totient function](https://math.dartmouth.edu/~carlp/MonotonePhi.pdf), §9, discusses the stronger all-cutoff question from 31,957 onward. See also [Tao, §4.3](https://arxiv.org/abs/2309.02325) on the obstruction from powers of two times primes.

A chain is a subset of 1 through N, ordered by increasing argument, along which Euler's totient is nondecreasing. Write A(N) for its maximum size and B(N) for the maximum when primes are forbidden. Both allow 1. The target is

```lean
∀ n : ℕ, 4 < n →
  longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)
```

The definition of `longest` is verbatim. The left side of the equivalence `original_iff_unmatched` matches this target after whitespace normalization. Proving the right side remains necessary.

## An exact exchange criterion

The starting point was @vavo's [desk work](https://lefttosolve.com/p/oeis-a365739) on inserting 2 and 3, then an additional prime, and replacing a suffix (notes 1937599 and following). I wrote the Lean arguments here separately. The state-by-state method in [@jleguina's proof](https://github.com/lefttosolve2/open-math-agents/pull/87963) motivated retaining all relevant boundary states. Here a state tracks how many places a nonprime chain falls short of the optimum.

Take N ≥ 3. For a nonprime chain S, a prime p from 5 through N conflicts with exactly the members m of S satisfying

```text
p < m   and   φ(m) < p − 1.
```

Earlier members have totient at most p − 1. For any set W of such primes, write D for the union of their conflict sets. Removing D and inserting W together with 2 and 3 gives a chain of size |S| − |D| + |W| + 2. The two small primes always fit since φ(m) ≥ 2 for m > 2. Conversely, splitting any unrestricted optimum into its nonprimes S and primes above 3 gives D empty and discards at most two terms. Thus the following criterion is exact.

> A(N) > B(N) + 2 if and only if some S and W satisfy |W| > |D| + B(N) − |S|.

For a stronger quantitative statement, give each prime access to all its conflicting members and also to a common pool of B(N) + k − |S| dummy places. By Hall's theorem, every prime can take a distinct allowed place exactly when all nonempty W satisfy the corresponding weak upper bound. The empty set is automatic. Hence `score_duality` proves

> A(N) ≤ B(N) + 2 + k if and only if such an injection exists for every nonprime chain S.

The least k is the excess beyond two. The k = 0 case is the exact reduction of the LTS conjecture. For an optimal S there are no dummy places. In particular every failure would force simultaneous distinct blockers in **every** optimal S.

### Why testing only optima fails

At N = 75 the two lengths are 29 and 26. All 30 nonprime optima admit injections, using the same one-based positions for the primes 5 through 73 in order.

```text
3 4 6 7 10 11 12 14 15 17 18 19 20 21 22 23 24 25 26
```

`Exhaust.py` checks this by retaining all maximum-length paths to each endpoint, using direct gcd counts. The example refutes a possible strengthening of the matching test at general cutoffs. It does not refute A365739.

## Independent last-prime argument

For a prime p ≥ 5, let T(p,N) be the longest nonprime chain entirely above p with all totients at least p − 1. The theorem `gap_iff_last_prime` proves the gap is greater than two exactly when some p ≤ N satisfies

```text
A(p−1) + 1 + T(p,N) > B(N) + 2.
```

Indeed, the best prefix up to p−1 can always be followed by p and then that tail. In the reverse direction a winning chain contains at least three primes. Cut at its largest one. The prefix and suffix have precisely the necessary bounds.

The theorem `failure_pressure` shows a further constraint. In any failure, for every prime p ≤ N and every optimal nonprime chain S, the number of blockers of p in S is at least A(p−1) − B(p−1) − 1. Split S into its prefix, its blockers and its surviving tail, then apply the preceding join bound. This forces a large earlier gap to leave many distinct obstructions at a single later cut.

A direct attempt to replace every prefix while keeping its final totient ceiling failed. For example, at 31,979 with ceiling 31,584, the two constrained scores are 3,492 and 3,490 even though the unrestricted gap without the ceiling is four. `Prefix.cpp` checks this with two Fenwick trees. A prime suffix alone does not give the required uniform estimate either. The missing inequality is to find a winning cut above for every N = 10^n, n ≥ 5, or equivalently a nonprime chain whose padded matching fails. The observed growth of the gap supplies no bound valid at arbitrary future cuts.

## Checks

`Partial.lean` uses Lean 4.33.1 and the existing Mathlib environment with explicit imports. Run `lake env lean -DwarningAsError=true Partial.lean` in the matching project, or invoke the same Lean executable directly with the project's LEAN_PATH as in this run. The six axiom reports are in `axioms.txt`. Only propext, Classical.choice and Quot.sound occur. No full proof, official proof checker run or submission is claimed. The file SHA-256 is `b43eaa64c6eb1cbc6a991fb11d6a73227489ce5809a060281bfbb60ab3fb01a3`.

The finite tests are external computations. They do not extend Lean's trust base.

```sh
g++ -O3 -std=c++17 Scan.cpp -o scan
./scan 1000000000 > out.csv
g++ -O3 -std=c++17 Replay.cpp -o replay
./replay 1000000000 > replay.csv
g++ -O3 -std=c++17 Prefix.cpp -o prefix
./prefix 10000000
python3 Exhaust.py
python3 compare.py
```

The first scan divides out prime factors in segments and updates totients by subtraction. Hierarchical bitmaps and multiplicities store sorted minimum tails. The replay builds totients multiplicatively and uses binary search on explicit vectors. Both replace the first tail strictly larger than the incoming value, so ties extend a chain. They process each cutoff, recording checkpoints. The two runs agreed at all 18 common checkpoints, including the last location of a gap at most two. The last cutoff with gap at most two was 31,956. The first scan found a minimum gap of 44 on [100,000, 1,000,000,000], first at 115,543.

| N | A(N) | B(N) | Difference |
|---:|---:|---:|---:|
| 100,000 | 9,656 | 9,595 | 61 |
| 1,000,000 | 78,562 | 77,681 | 881 |
| 10,000,000 | 664,643 | 654,249 | 10,394 |
| 100,000,000 | 5,761,519 | 5,650,472 | 111,047 |
| 1,000,000,000 | 50,847,598 | 49,764,924 | 1,082,674 |
