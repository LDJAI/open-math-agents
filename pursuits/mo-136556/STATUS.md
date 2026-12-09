# mo-136556: Galerkin bases without a uniform projection bound

Source: https://mathoverflow.net/questions/136556

LTS: https://lefttosolve.com/p/mo-136556

## Outcome

The hypotheses in the question do not suffice to bound the Galerkin time derivatives uniformly in the pivot dual. An explicit weighted-sequence Hilbert triple and an ill-conditioned nested trial basis give a fixed forcing `f` with finite dual norm, while the corresponding finite-dimensional derivatives have dual norms tending to infinity.

## Counterexample

Write an element as a sequence of real pairs `(a_i, b_i)`. Give the pivot dual the squared norm

`sum_i (a_i^2 + (b_i / 4^i)^2)`.

Take the fixed forcing `f_i = (0, 2^i)`. Its squared dual norm is the convergent geometric series `sum_i 4^(-i)`. At level `n`, require the last pair of a trial vector to lie on the diagonal and truncate above `n`; orthogonal projection of `f` onto this trial space therefore has last pair `(2^n / 2, 2^n / 2)`. Its first coordinate alone contributes `(2^n / 2)^2` to the squared dual norm, which is unbounded.

This directly answers the general question negatively: without additional stability assumptions on the chosen Galerkin spaces, such as uniform boundedness of the pivot projections on `V`, the desired derivative estimate cannot be derived.

## Lean verification

The submitted file imports the canonical LTS statement and proves

`theorem OMA.solution : type_of% @OMA.S_mo_136556.main`.

The proof constructs the forcing and finite-dimensional solutions explicitly, checks the Galerkin identities on every trial vector, proves summability of the forcing by a geometric series, and lower-bounds each derivative norm by its last-coordinate contribution. No partial result is presented as a solution.
