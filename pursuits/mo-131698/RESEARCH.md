# mo-131698: Topology of asymmetric symmetric products

Status: mathematical counterexample found; exact Lean disproof not completed.

## Frozen target

- LTS: <https://lefttosolve.com/p/mo-131698>
- Original source: <https://mathoverflow.net/questions/131698>
- Source date: 2013
- LTS status checked 2026-12-09: `Open problem, stated in Lean 4`
- Upstream statement commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Accepted statement file: `statements/mo-131698.lean`
- Declaration: `OMA.S_mo_131698.main`

The exact target is

```lean
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)]
    (m : ℕ) (E : Fin m → CWComplex.Subcomplex (Set.univ : Set X)),
    (∀ i, IsSimplyConnected (E i : Set X)) →
    SimplyConnectedSpace (Quotient (permSetoid fun i => (E i : Set X)))
```

The source has no answers and no comments. Exact-title searches found no resolution beyond the
source and LTS listing. No earlier LDJAI pursuit or private evaluation contains this target.

## Counterexample

Let `X` be a circle with the CW structure having two vertices `p,q` and two closed one-cells
`A,B`, each joining `p` to `q`. Thus `A` and `B` are closed interval subcomplexes,
`A ∩ B = {p,q}`, and each is connected and simply connected. Take `m = 2`, `E 0 = A`, and
`E 1 = B`.

The saturation in `X²` is

`Y = (A × B) ∪ (B × A)`.

Every orbit of the transposition action meets `A × B`. Two points of `A × B` represent the same
orbit only when they are equal, except that `(p,q)` and `(q,p)` are interchanged. Indeed, if
`(a,b) ∈ A × B` and its swap `(b,a)` also lies in `A × B`, then `a,b ∈ A ∩ B = {p,q}`.
The pairs `(p,p)` and `(q,q)` are fixed, leaving exactly the one nontrivial identification.

This set-theoretic reduction is also topological. The inclusion `A × B → Y` followed by the orbit
map is a continuous surjection. Its kernel relation is exactly the relation just described.
Moreover, `Y` is compact Hausdorff and a finite group acts on it, so its orbit relation is closed
and `Y/S₂` is Hausdorff. The induced continuous bijection from the compact quotient of `A × B`
to `Y/S₂` is therefore a homeomorphism.

After choosing homeomorphisms `A ≅ [0,1]` and `B ≅ [0,1]` with common endpoints aligned,
therefore

`Y / S₂ ≅ [0,1]² / ((0,1) ∼ (1,0))`.

This quotient is not simply connected. One standard CW calculation subdivides the boundary at
the two identified corners. Its one-skeleton after the identification is a wedge of two circles;
the square is a two-cell attached along the product of the two generators. Hence

`π₁(Y/S₂) ≅ ⟨a,b | ab = 1⟩ ≅ ℤ`.

Equivalently, identifying two distinct boundary points of a contractible CW complex adds one
circle up to homotopy, so the quotient is homotopy equivalent to `S¹`. This disproves the
original universal claim and the accepted Lean statement.

## Lean pursuit and exact blocker

The counterexample requires three pieces that are not currently packaged in Mathlib at the
required level:

1. an explicit classical `CWComplex` instance for the two-vertex, two-edge circle and
   `CWComplex.Subcomplex` values for its two arcs;
2. a homeomorphism from the `permSetoid` quotient to a square with two opposite corners
   identified;
3. a checked computation that this quotient has fundamental group `ℤ`, or at least is not
   simply connected.

The current topology library contains the general fundamental-group and CW-complex definitions,
but the search found no circle fundamental-group computation or ready two-edge circle CW instance.
Building those foundations is substantially larger than the elementary counterexample. No
`proofs/mo-131698.lean` file is created because the exact target has not been checked end to end,
and no axiom, `sorry`, or unchecked surrogate is being presented as a solution.

## Technique audit

The current LTS top ten were reviewed before attack. This pursuit borrows the recurring successful
pattern of freezing the exact declaration, looking first for the smallest explicit counterexample,
reducing the quotient to a familiar finite CW model, and keeping mathematical discovery separate
from the final checker and submission gate.

