# FusibleNumber.conj_7_1 pursuit

## Frozen target

- LTS: https://lefttosolve.com/p/FusibleNumber.conj_7_1
- Upstream declaration: `FormalConjectures.Paper.FusibleNumber.FusibleNumber.conj_7_1`
- Pinned formal-conjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Original source: Erickson, Nivasch, and Xu, *Fusible numbers and Peano arithmetic*, arXiv:2003.14342 (2020), published in LMCS 18(3), 2022.
- Status checked on 2026-12-09: LTS lists the exact declaration as Open (Lean). The source paper states Conjecture 7.1, and the current literature/LTS record contains no full proof or disproof.

The exact target says that if `x < y` are consecutive fusible numbers, `m = y - x`, and a fusible
`q` lies in the half-open window

`[y + 1 - m / 2^n, y + 1 - m / 2^(n+1))`,

then the uniquely determined canonical fusion partner

`2*q - 1 - x - (2 - 1 / 2^n)*m`

is fusible.

## Existing frontier reviewed

The accepted LTS reduction `FusibleNumber.conj_7_1.R1` proves the `x = 0` case and reduces the
positive case to a reflected endpoint invariant plus strict-interior windows. The endpoint invariant
is now proved. The unresolved mathematical core is the strict-interior representation-exchange step,
especially at predecessor-free bases and for representations whose smaller factor is above the limit
`2*y - x`.

I followed the successful LTS pattern of freezing the declaration, splitting endpoints from strict
interiors, ordering the top-level fusion representation, and rejecting shift identities after checking
their exact counterexamples in the prior LTS notes.

## New checked lemma

`FusibleFactorLocalization.lean` proves:

> If `x < y` are consecutive fusible numbers and a fusible `q` satisfies `x + 1 ≤ q`, then `q`
> has an ordered top-level representation `q = (a+b+1)/2` with `y ≤ a ≤ b` and
> `|a-b| < 1`.

The proof uses the exact upstream inductive definition of `IsFusible`. If `a ≤ x`, admissibility
forces `b < a+1 ≤ x+1`, hence `q < x+1`, contradiction. Thus `x < a`; the absence of a fusible
number in `(x,y)` gives `y ≤ a`, and therefore `y ≤ b`.

Checker command:

```text
lake env lean FusibleFactorLocalization.lean
```

Result: accepted with no errors. Axiom audit for the strongest lemma reports only `propext`,
`Classical.choice`, and `Quot.sound`.

## Exact remaining obstacle

Factor localization does not give the required exchange. Given `y ≤ a ≤ b` and
`q = a ~ b` in the `n`th strict window, the missing theorem must replace `(a,b)` by the canonical
left factor `X_n = x + (2 - 2^-n)(y-x)` while proving `a+b-X_n` is fusible. Existing exact
counterexamples rule out the obvious half-translation, interval-of-valid-factors, and factor-through-
the-limit lemmas. No induction closing that representation-exchange step was found.

## Outcome

Partial progress only. The exact LTS theorem is neither proved nor disproved, so no proof file was
submitted to LTS and this material must not be represented as a full solution.
