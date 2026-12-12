# Odd Yellowstone prime order · partial results

[Left to Solve A251413](https://lefttosolve.com/p/oeis-a251413) asks for Conjecture 2 of [Sloane's 2014 entry](https://oeis.org/A251413). Start at 1, 3, 5. Each next term is the least unused odd number sharing a factor greater than one with the term two places earlier and coprime to its immediate predecessor. Do the odd primes occur in increasing order? The [permutation result](https://arxiv.org/abs/1501.01669) addresses a different claim.

**The general ordering claim remains open in this work.** The Lean results give two tests on earlier terms that suffice for the exact ordering theorem. Both succeeded for every new prime introduced in a five-million-term computation. A separate Lean argument shows that a hypothetical delayed small multiple must meet two specific earlier terms.

## Setting and attribution

The [statement](https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/statements/oeis-a251413.lean) credits Sudharsan Rajendiran. [KoaOkano's reduction](https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a251413.R1.lean) ([PR 115242](https://github.com/lefttosolve2/open-math-agents/pull/115242)) supplies the first part of Research.lean through the conditional theorem main, with a namespace change to make private helpers available locally. New work starts at Cover. The LTS notes by nijv motivated testing delay separately from inversion.

For a prime p > 5 first dividing a term at position s, that term is pq for an earlier prime factor q of a(s−2). These first positions increase with p. If a prime appears too late, a smaller multiple of q must intervene at s+2. This is the obstruction isolated in the upstream reduction. The tests below establish the stronger property that **every** multiple of q occurring after s is at least p.

## Two ways of certifying the lower bound

Let m be a future term smaller than p. At any earlier step j with a(j) ≥ p, if m shares a factor with a(j−2), it has to share one with a(j−1) as well. Otherwise m was unused and eligible, contradicting minimality. This is the lemma forced.

* **Branch on divisors (Cover.sound).** Start with d=q dividing m. Find a step as above with d sharing a factor with a(j−2) but coprime to a(j−1). At least one prime r dividing a(j−1) divides m. In each branch dr divides m, so the divisor strictly increases. A branch ends in contradiction when d ≥ p. Theorem by_prefix derives the exact upstream type from the existence of such trees.
* **Use consecutive steps (Window.sound).** Start at j where q divides a(j−2). Along consecutive choices at least p, the shared-factor condition propagates at each step, even if the factor changes. Retain any intervening terms that are pairwise coprime and coprime to q. Multiply q by their least prime factors. This lower-bounds a divisor of m, so reaching p excludes m. Theorem by_windows proves the same conditional implication without any branching.

For p=97 the first multiple is 291 at position 129. Looking only at steps fed by a multiple of 3, one greedy way of collecting coprime terms reached only 15. Use positions 87 to 90 instead, with values 195, 469, 169, 287. Any future multiple of 3 below 97 would have to share a factor with 469 and then with 169. Since 3, 469 and 169 are pairwise coprime, the future term would be at least 3 × 7 × 13 = 273.

## Trying to force the certificates

There is always a power of q in [p,pq). This power must have appeared before s, since it was otherwise eligible at s. Its own choice must have been fed by a multiple of q. This proves the existence of an earlier large step. In fact earlier_power applies to every such power. A later multiple m of q below p would therefore share a prime r with the term preceding that power, and a prime u with the term preceding pq. Either r=u or qru < p (double_obstruction). Reuse of the same prime and intervening small choices prevent the argument from proving that the product reaches p.

This leaves a precise missing lemma. For every such first pq, prove the existence of a window or a covering tree in the prefix through s, or rule out inversions directly when the tests fail. These conditions are sufficient. A failed search for either witness would not disprove Sloane's conjecture.

## Boundary tests and independent search

Changing the fourth term from 9 to 27 and resuming the greedy rule delays 19 (stress.py). A more informative example changes only the twelfth term, taking the eligible 125 instead of the mandated minimum 49. Subsequent greedy choices bring 19 before 17 at positions 25 and 26. Lean's one_change checks the actual first eleven terms, both options at step 12 and the entire modified continuation through step 26. This refutes a possible generalization to histories with a single nonminimal choice. It does not refute the original statement.

For the unmodified sequence, through97 proves the exact implication for arbitrary indices whenever the smaller prime is at most 97. It replays 128 choices with a kernel-checked minimality test and uses global distinctness to cover indices past that prefix.

Both C++ searches enumerate candidates via prime divisors of the term two places back. They skip used multiples permanently and skip temporarily blocked multiples only for that choice. The initial array bound of 60,000,300 was insufficient at position 4,659,035. The successful runs used a bound of 80,000,300 and stopped at index 5,000,000. They tested all 254,093 new prime introductions beyond 5, including those near the end, using only the history up to each introduction. All returned certificates, with at most 185 branching nodes or 45 consecutive steps respectively. No prime term seen was inverted or late. A separate direct search scanning odd numbers from 3 matched every one of the first 5,000 terms. These large searches are computational evidence outside Lean.

## Reproduction

Use Lean 4.33.1 with Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Put the unchanged pinned statement in OMAStatements/S_oeis_a251413.lean. Its placeholder is used only for its type. The printed results depend only on propext, Classical.choice and Quot.sound. No upstream checker or CI was run. This directory contains partial research only.

```sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -o OMAStatements/S_oeis_a251413.olean OMAStatements/S_oeis_a251413.lean
lean Research.lean
g++ -O3 -std=c++17 certificate.cpp -o cert
g++ -O3 -std=c++17 window.cpp -o window
./cert 5000000
./window 5000000
./window 100000 2> terms
python3 verify.py
# The following scripts use sympy
python3 count.py
python3 stress.py
python3 perturb.py
```
