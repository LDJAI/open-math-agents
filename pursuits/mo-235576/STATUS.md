# mo-235576 pursuit status

Run: 2026-12-09 13:10 UTC  
LTS: https://lefttosolve.com/p/mo-235576  
Source: https://mathoverflow.net/questions/235576/on-even-almost-perfect-numbers-other-than-powers-of-two

## Frozen target

```lean
theorem main : ∀ b q : ℕ, Odd b → 1 < b → ¬ b.Prime → q.Prime →
    b ^ 2 - 1 = q * properSigmaSq b → ∃ k : ℕ, 1 < k ∧ b = 3 ^ k
```

Here `properSigmaSq b = sigma 1 (b ^ 2) - b ^ 2`. The LTS root was still Open (Lean), had no accepted solution, and had no active lease when checked. The 2016 source had no answer. Current literature and a recent computational/formal report still state a remaining general gap rather than a resolution.

## Pursuit

The high-yield route is to split on whether `b` is a prime power. If `b = p^a`, multiplicativity of `sigma` gives

`(b^2 - 1) / properSigmaSq b = p - 1`.

Because `b` is odd and the quotient is prime, `p - 1` is an even prime, hence `p = 3`, giving the stated conclusion in the prime-power case. The unsolved case is therefore exactly an odd `b` with at least two distinct prime factors.

I reviewed the current top-ten LTS contributors and applied the recurring pattern visible in their successful work: freeze the exact declaration, isolate the smallest decisive obstruction, exploit existing reductions instead of duplicating them, and do not publish a partial lemma as a root proof. LTS already contains reductions separating the quotient-two case and the `q > 2`, `q < minFac b` case, plus one solved substep. Those reductions leave the same general multi-prime Diophantine obstruction.

Known exhaustive searches are much stronger than a useful new search in this run: the source reports no non-power-of-three prime quotient below `10^8`, and the recent report checks the stronger divisibility condition for odd `b <= 10^10`. Repeating a smaller search would not be progress. No proof or counterexample was obtained, and no Lean root proof exists to check for axioms.

## Exact blocker

For an odd non-prime-power `b`, prove that

`properSigmaSq b ∤ b^2 - 1`

whenever the quotient would be prime, equivalently close the remaining multi-prime cases in the accepted LTS reductions. This is the unresolved arithmetic core, not a Lean engineering gap.

## Submission status

No `proofs/mo-235576.lean` was created. Nothing was submitted to LTS because there is no complete proof or disproof to submit.
