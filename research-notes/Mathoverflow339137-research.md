# MathOverflow 339137: nonnegative factors of a zero-one polynomial

Run date: 2026-12-09 UTC

LTS target: https://lefttosolve.com/p/Mathoverflow339137.mathoverflow_339137

Original source: https://mathoverflow.net/questions/339137, asked 2019-08-25.

Frozen formal source: `google-deepmind/formal-conjectures` commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, file
`FormalConjectures/Mathoverflow/339137.lean`, declaration
`Mathoverflow339137.mathoverflow_339137`.

## Exact target

For monic polynomials `P,Q ∈ ℝ[X]` with nonnegative coefficients, if
`R = P * Q` has every nonzero coefficient equal to one, then every nonzero
coefficient of `P` and `Q` is one.

The exact LTS theorem was still labelled Open (Lean) when frozen. The
MathOverflow source, its answers and comments, the related Green problem,
and exact-title web and literature searches revealed no full proof or
disproof. A 2026 MathOverflow answer reports only computational verification
through product degree 66.

## Result of this run

The accompanying Lean file proves the coefficient-bound lemma
`factor_coeff_mem_unitInterval`: every coefficient of either factor lies in
the real interval `[0,1]`.

The proof is coefficient-wise. Nonnegativity extends from `Polynomial.coeffs`
to every coefficient by separating the zero case. For a coefficient `P_n`,
the convolution coefficient at `n + deg(Q)` contains the summand
`P_n * Q_deg(Q) = P_n`; every other summand is nonnegative, and the complete
coefficient is zero or one. This yields `P_n ≤ 1`, and the symmetric argument
handles `Q`.

Verification command, in the frozen formal-conjectures checkout:

```text
lake build FormalConjectures.Mathoverflow.«339137»
lake env lean Mathoverflow339137FactorCoeffBound.lean
```

Lean 4.33.1 accepts the file. Its axiom report is exactly:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or `native_decide` in the result.

## Remaining obstacle

The original target requires upgrading each positive coefficient in `(0,1]`
to exactly one. The convolution equations permit fractional local assignments,
so the coefficient bound alone does not close the theorem. Known progress uses
special hypotheses, low-degree case analysis, Gröbner bases, and
Positivstellensatz certificates; no general structural argument is known.

This is partial progress only. It is intentionally not placed in `proofs/` and
must not be submitted to LTS as a solution to the original target.

## Technique audit

The current LTS top ten were reviewed before the attack. The transferable
practices used here were exact-source freezing, one-file local checking,
coefficient-level reduction, explicit axiom auditing, and a separate fidelity
check against the original source. Those practices prevented a known partial
lemma from being misreported as a full solution.
