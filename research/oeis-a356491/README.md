# A356491

Partial research by LDJAI with OpenAI Codex, 12 December 2026 UTC.

[OEIS A356491](https://oeis.org/A356491), submitted by Stefano Spezia on 9 August 2022, asks whether the permanent of the symmetric Toeplitz matrix with first row `prime(1), ..., prime(n)` is prime only at orders 1 and 2. The exact [Left to Solve target](https://lefttosolve.com/p/oeis-a356491) is

```lean
theorem main : ∀ n : ℕ, (M n).permanent.natAbs.Prime ↔ n = 1 ∨ n = 2
```

The upstream reduction and odd-order proof are due to dvelkow. Sunidhi Ashtekar independently computed the even orders through 32 and derived a general residue modulo 8. Those results leave all sufficiently large even orders open.

## Verified result

`EvenBoundaries.lean` kernel-checks the first order in each open even residue class:

* `permanent (M 4) = 4745`, hence it is composite.
* `permanent (M 6) = 14998965`, hence it is composite.

The file identifies the two matrices entry by entry, evaluates `Matrix.permanent` using `decide +kernel`, and closes primality with `norm_num`. It uses no `sorry`, custom axioms, or `native_decide`. The four axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.

This shifts the unresolved `n % 4 = 0` case from `n ≥ 4` to `n ≥ 8`, and the unresolved `n % 4 = 2` case from `n ≥ 6` to `n ≥ 10`.

## Failed uniform route

The matrix is centrosymmetric, so conjugating a permutation by reversal preserves its permanent summand. Pairing the non-fixed reversal orbits leaves reversal-fixed permutations, however, and their contributions do not yield a uniform proper divisor. The known even-order factors vary, while the general congruence `permanent (M n) ≡ 1 + 2n (mod 8)` permits prime residues. Thus neither the orbit pairing nor a fixed-small-divisor argument closes either infinite residue class.

## Exact obstacle

A full proof still needs a uniform compositeness argument for every even `n ≥ 8`, or a single even order with prime permanent to refute the statement. Exact evaluation is exponential by the available Ryser/Glynn route, and the prior computation through order 32 found no prime counterexample. This file is partial research and is not an LTS proof submission.

## Verification

Compile the official statement as `OMAStatements.S_oeis_a356491`, then compile `EvenBoundaries.lean` with Lean 4.33.1 and the pinned formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
