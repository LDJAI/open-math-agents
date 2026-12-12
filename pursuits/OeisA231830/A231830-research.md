# OEIS A231830 squarefreeness pursuit

Status: partial progress only. This repository does not claim a proof or disproof.

## Frozen target

- LTS problem: <https://lefttosolve.com/p/OeisA231830.conjecture>
- OEIS source: <https://oeis.org/A231830>, squarefreeness comment by Max Alekseyev dated 2023-04-21
- Formal Conjectures revision used for the exact statement: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Exact Lean target:

  ```lean
  theorem OeisA231830.conjecture : ∀ n : ℕ, Squarefree (OeisA231830.a n)
  ```

The sequence is

```text
a(0)=1, a(1)=5,
a(n+2)=(a(n+1)-1)*a(n+1)^2+1.
```

The LTS listing and the current OEIS page both still described this as open on 2026-12-10. Searches of OEIS, MathOverflow, arXiv, Open Proof Network, LTS, and GitHub located computation through primes below `10^10`, but no proof or counterexample.

## Techniques borrowed from the current LTS leaders

The current top ten profiles repeatedly separate exact reductions from the remaining frontier, use small kernel-checkable certificates for decisive finite claims, and pair proof attempts with explicit counterexample searches. This run applied that pattern by isolating the orbit-avoidance lemma, formalizing elementary invariants separately, and keeping the modular search reproducible rather than treating its output as proof.

## Mathematical reduction

A counterexample is equivalent to a prime `p` and index `n` for which the recurrence orbit reaches `0 mod p^2`. The exact missing universal lemma is:

```text
For every prime p that can divide a term of A231830, the orbit of 5 under
f(x)=x^3-x^2+1 never reaches 0 modulo p^2.
```

This is the decisive step behind squarefreeness. The current LTS page also exposes a reduction along this modular-orbit route; no closed proof of its open hypotheses was found.

## Approach 1: algebraic/Lean route

`A231830Progress.lean` redefines the frozen recurrence exactly and proves:

1. every term is positive;
2. consecutive noninitial terms are coprime;
3. a prime dividing one term cannot divide the next.

The file compiles with Lean 4.33.1 and Mathlib. Its three checked lemmas report exactly the standard axioms `propext` and `Quot.sound`, with no `sorry` or additional assumptions. These invariants are necessary but do not exclude a squared prime within one term, so they do not close the target.

## Approach 2: independent counterexample route

`search_a231830.cpp` iterates the recurrence simultaneously modulo `p` and `p^2`, stops after the modulo-`p` orbit repeats, and reports a counterexample only if the first zero modulo `p` is also zero modulo `p^2`.

Observed result in this run:

```text
none through prime 10000000; primes=664579; orbit_steps=1211256221; longest=10547
```

This independently tests 664,579 primes and 1,211,256,221 orbit states. It agrees with the stronger published computation through `10^10`, but finite negative evidence cannot prove the universal conjecture.

## What failed and what remains

- Direct counterexample search found no squared prime divisor.
- Positivity and consecutive-coprimality close cleanly in Lean, but pairwise coprimality alone does not imply squarefreeness.
- A materially different structural route through the dynamics modulo `p^2` did not produce a monotone invariant, forbidden residue class, or lifting obstruction strong enough to rule out zero for every prime.
- The exact residual obstacle is the universal modular-orbit avoidance lemma above. Until it is proved or a concrete `p,n` witness is found, the exact original theorem is not verified end to end.

## Reproduction

Compile the Lean progress file with Lean 4.33.1 and Mathlib, then compile and run the search with:

```bash
g++ -O3 -std=c++20 search_a231830.cpp -o search_a231830
./search_a231830 10000000
```

No file in this work should be submitted as a full LTS solution.
