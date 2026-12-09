# MO 374371: self-duality of elementary symmetric cones

Status: full disproof of the original MathOverflow question, Lean-verified.

Source: https://mathoverflow.net/questions/374371

## Result

For n = 4 and k = 3, no real parameter alpha makes

`Gamma(3,4) = {x in R^4 : e1(x), e2(x), e3(x) >= 0}`

self-dual for the pairing

`B_alpha(x,y) = x dot y + alpha * e1(x) * e1(y)`.

This refutes the universal source question.

The obstruction is:

1. Acuteness applied to `u = (0,0,0,1)` and `v = (3/8,3/8,3/8,-1/8)` forces `alpha >= 1/8`.
2. Every `x in Gamma(3,4)` satisfies `x3 + x4 >= 0`.
3. For `c = 2*alpha/(1+4*alpha)`, the vector `z = (-c,-c,1-c,1-c)` lies in the dual cone because `B_alpha(z,x) = x3+x4`, but `e3(z) = 2*c*(1-c)*(2*c-1) < 0`, so `z` is not in `Gamma(3,4)`.

## Verification

Checked with Lean 4.33.1 and Mathlib.

Exact theorem: `Mo374371.no_self_dual_parameter : ¬ ∃ α : ℝ, SelfDual α`

Axiom audit: `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, custom axiom, or `native_decide`.

SHA-256: `725bee35122ae5dfc5bf5c917584c3745d43a7e8470d22d48cbd895ad3f3a2e9`.

## LTS compatibility note

LTS currently formalizes only the known special case `Gamma(n,n)` equals the positive orthant. That canonical theorem is not the source question about self-duality for every k, so this source-faithful disproof is intentionally stored under `pursuits/mo-374371` rather than falsely submitted as a proof of the current mismatched canonical theorem. A statement correction is required before LTS can accept the disproof end to end.
