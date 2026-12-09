# MO 153544: determining a Hilbert polynomial from initial values

Status: partial progress only. Do not submit as a full LTS solution.

## Frozen source

- LTS: https://lefttosolve.com/p/mo-153544
- Original source: https://mathoverflow.net/questions/153544
- LTS status checked 2026-12-09 UTC: **Open, needs a Lean statement first**.
- The MathOverflow question dates to 2014, has no answers, and asks when a few
  small values of an `m`-primary Hilbert function suffice to identify its
  eventual Hilbert polynomial.

## Mathematical result

Without additional hypotheses or an a priori regularity bound, no fixed finite
initial window determines the Hilbert polynomial across all examples.

For any `N`, compare the standard graded algebras

```text
A = k[x,y] / (y^2)
B_N = k[x,y] / (y^2, x^(N+1)y).
```

Both have Krull dimension one. In degree zero both have dimension one. For
positive degrees through `N+1`, each has basis `x^d, x^(d-1)y`, so the graded
dimensions are two. Thereafter `A` still has those two basis monomials, while
`B_N` has only `x^d`. Thus their Hilbert functions agree on any prescribed
finite window but their eventual Hilbert polynomials are the distinct constants
two and one.

Localizing at the homogeneous maximal ideals gives the intended one-dimensional
Noetherian local examples with the maximal ideals as primary ideals. The
associated graded rings retain the displayed standard-graded Hilbert functions.

## Lean verification performed

`Mo153544Window.lean` verifies, for every `N`, exact finite-window agreement,
the two distinct eventual tails, and a concrete later disagreement. It compiles
with Lean 4.19.0 and Mathlib 4.19.0. `#print axioms` reports only `propext` and
`Quot.sound`.

## Exact remaining obstacle

Mathlib 4.19.0 has no ready local-ring Hilbert-function API. A faithful LTS
statement must first define `length(I^n/I^(n+1))`, then the proof must connect
the explicit quotient/localization construction to those lengths and establish
Noetherianity, locality, maximal-primary status, dimension one, and the two
eventual Hilbert polynomials. Until that bridge is checked, the current Lean
file is a certified bottleneck lemma, not an end-to-end proof or disproof of the
original research question.

## Reproduction

```bash
lake env lean pursuits/mo-153544/Mo153544Window.lean
```
