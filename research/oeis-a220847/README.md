# A220847 | Partial progress, 12 December 2026

The question in [Krizek's OEIS entry](https://oeis.org/A220847) is whether the reduced numerators of the Engel sums of the positive divisors are injective. [Left to Solve](https://lefttosolve.com/p/oeis-a220847) uses positive indices. No full solution or submission is claimed.

## Source and verification

I used [the statement by Sudharsan Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/38e18022a0cca9ef6c8cf05909e197f0261270d6/statements/oeis-a220847.lean) and [the R1 reduction by diptobiswas](https://github.com/lefttosolve2/open-math-agents/blob/38e18022a0cca9ef6c8cf05909e197f0261270d6/reductions/oeis-a220847.R1.lean). Scale.lean preserves the definitions and makes the open proposition a definition called Target. It includes the proofs of append_max, size_bounds, num_formula and denominator_square from R1. This lets Lean check the new results without importing a placeholder proof. Earlier desk work established the two leading Horner digits and restrictions on prime supports. I use the same peeling idea, then compare both indices at a common scale. The congruence lemma is separated from the order argument, following the modular structure of the proof of mo-504693.R1.H1 on the faddat profile.

With Mathlib for Lean 4.33.1, run `lake env lean Scale.lean` in a configured project. The local check used lean directly with explicit LEAN_PATH and selective imports. The recorded output in axioms.txt covers the five named theorems. No upstream CI or LTS checker is claimed.

## Finite scales for every ratio

Write F(n) for the reduced numerator. Scanning the divisors in increasing order starts at zero and updates the accumulator by multiplying by the divisor and adding one. R1 proves that this needs no further cancellation. If p is the least prime factor of n, the two largest divisors are n and n/p, so

    F(n) = 1 + n + n(n/p)t

for a nonnegative integer t. Write the inputs as gu and gv with 1 < u < v. Put c equal to the larger of their least prime factors. Then g divides c times each second-largest divisor. Indeed, when that divisor's removed prime is smaller than c, it cannot divide g, so it divides the corresponding multiplier. Cancelling g from an equality and multiplying by c now gives

    g divides c(v-u).

If c does not divide g, it cancels. Otherwise it is the smallest prime factor of g and is at most the larger of the least prime factors of u and v. Thus every scale is a divisor of v-u or such a divisor times a prime at most that bound. In particular g ≤ v(v-u). The separate chain lemma excludes u = 1 by comparing the divisor products. Scale.exact_reduction proves equivalence to the remaining finite test for each coprime ratio.

## A different comparison

For an increasing finite set of divisors S, let P be its product and F the Horner numerator. Inserting a new minimum b changes the pair to (bP, P+F). If every element exceeds k, then kF < P by induction. If k belongs to the set then kF ≥ P. Cancelling any common initial segment gives strict ordering of F/P at the first different divisor.

For m < n with equal divisor counts, P(m) < P(n). So if F(m) = F(n), the first divisor present in just one list has to belong to m. Lex.first_mismatch proves this for all nondecreasing divisor counts. This comparison and the scale restriction alone do not finish the problem. For example 18 and 20 pass both necessary tests and 20 divides F(18)-1, yet the numerators are 9901 and 13221. Running limits.py finds 39 such pairs through 3000 under its additional size and divisor-count filters.

## Independent searches

Run with a C++17 compiler and GMP.

```sh
g++ -O3 -std=c++17 scan.cpp -o scan && ./scan 10000000
g++ -O3 -std=c++17 ratios.cpp -o ratios && ./ratios
g++ -O3 -std=c++17 powers.cpp -lgmpxx -lgmp -o powers && ./powers 250000
python3 limits.py
```

* The divisor sieve found no repeated unsigned 64-bit residue through 10,000,000. A first attempt at 20,000,000 was killed for resource use. No conclusion is drawn for that larger range.
* The ratio test covered 303,192 reduced ratios with 1 < u < v ≤ 1000 and all 19,627,433 scales in the short lists. It found no equal residues. The largest input was 979,134,757. Each divisor of gu is a product of divisors of g and u, with duplicates removed. Both residue searches are one-sided exact exclusions since equal integers have equal residues.
* For every m from 2 to 250,000 and any prime-power partner p^k, k ≥ 2, the numerator polynomial in p has degree T = k(k+1)/2 and coefficients zero or one. Its value lies from p^T inclusive to (p+1)^T exclusive by the binomial theorem. Thus p is the integer T-th root rounded down. Once 2^T exceeds F(m), there are no candidates. The exact integer search checked 2,793,047 possibilities after skipping identical indices. There were no extra equalities even allowing composite bases in the polynomial test.

These computations are external to Lean. The unsolved step is to exclude equalities on the remaining short lists for unbounded coprime ratios. In particular g = 1 always survives the scale restriction, and the first-divisor comparison can favor the smaller input. Neither a general proof nor a counterexample follows from these tests.
