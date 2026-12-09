# mo-396438 research record

## Target

LeftToSolve problem `mo-396438`, sourced from MathOverflow question 396438:
for every `i >= 1` and every positive `m`, does the recurrence `a i` hit `m`
infinitely often?

The exact frozen Lean declaration is `OMA.S_mo_396438.main` from
`statements/mo-396438.lean`. The target was still listed **Open (Lean)** when
leased by LDJAI. The source question dates to 2021 and has no answer. The LTS
board contains substantial partial results, but no full proof or disproof.

## Selection audit

This run privately evaluated 20 fresh Open (Lean) listings and 30 fresh Open
(to state) listings after checking current LTS status, source age, source and
literature resolution status, upstream proof/PR state, earlier LDJAI work, and
the exclusions for hill climbs and numerical variants. No candidate remained
at whole-path difficulty 5 or below. This target was selected from the tied
easiest difficulty-7 group using mathematical intrigue and personal interest.

The private 50-row evaluation CSV is intentionally not in this repository.

## Attack and prior applicable techniques

The current LTS top contributors repeatedly use exact target pinning, short
local transition lemmas, computation to falsify proposed invariants, and an
explicit kernel/axiom audit. Applied here, the recurrence has a useful
two-reflection normal form: when neither of two consecutive values is divisible
by `d = i + 1`, two steps increase the low value by one. Existing LTS work has
already converted this into exact inverse formulas, sparse-value estimates,
and the reduction that surjectivity would imply infinite recurrence.

The missing mathematical step is not a formalization detail. One must force
arbitrarily late visits to a prescribed value, equivalently control the residue
classes or division towers reached by the single deterministic orbit. Existing
density and Cantor-set restrictions do not supply that recurrence mechanism.

## New checked partial result

`partials/mo-396438-initial-segment.lean` proves directly for the frozen recurrence that before the
first possible division,

`a_i(n) = floor((n + 1) / 2)` for `0 < n < 2(i + 1)`.

Consequently every positive target at most `i + 1` occurs in the initial
segment, and every positive target at most `i` occurs there at least twice.
These are exact kernel-checked lemmas with no `sorry` in the proof file. They do
not prove the infinite-recurrence target and are not presented as a solution.

Verification uses Lean 4.33.1 and Mathlib 4.33.1:

```text
lake env lean partials/mo-396438-initial-segment.lean
```

## Outcome

Partial progress only. The exact remaining obstacle is proving that, for each
fixed positive `m`, the orbit enters one of the exact inverse branches leading
to `m` at arbitrarily large indices. No complete file was submitted to LTS.
