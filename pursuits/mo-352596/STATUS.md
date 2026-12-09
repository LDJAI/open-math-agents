# mo-352596: A question on trig series

Run date: 2026-12-09 UTC

## Status

Partial progress on the original MathOverflow problem. The exact current LTS theorem, which is only the two-frequency case, is proved in Lean without `sorry`. This is not a full solution of the original smooth infinite Fourier-series problem and must not be submitted as one.

Source: https://mathoverflow.net/questions/352596/a-question-on-trig-series

LTS: https://lefttosolve.com/p/mo-352596

Pinned LTS statement revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Exact LTS theorem

For real `a,b`, the identity with frequencies 1 and 2 holds for every real `x` if and only if `a = 0` or `b = 0`. At `x = pi/2`, it simplifies to `-2ab = -ab`, hence `ab = 0`; the converse is ring normalization.

Lean accepted the theorem with axioms `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

## Original-source progress

Put `F(x) = sum_k (a_k/k) sin(kx)` and `u(x) = sum_k a_k sin(kx)`. The identity says `F u' - u F' = 0`, so `F = c u` on each nonzero component of `u`. A global constant would force a single frequency by Fourier uniqueness.

The full finite-support case follows: if `q > r` are the two largest active frequencies, the coefficient of `sin((q+r)x)` in the Wronskian is `a_q a_r (q-r)^2/(2qr)`, which is nonzero.

The residual obstacle is the infinite smooth case. It has no largest active frequency, and common flat zeros prevent the elementary Wronskian argument from gluing the local constants. A full solution needs nonlocal unique continuation or a rapidly decreasing counterexample.

## Submission

No direct LTS solution submission was made. The current Lean declaration is a two-frequency special case, while the source asks about arbitrary smooth sine series.
