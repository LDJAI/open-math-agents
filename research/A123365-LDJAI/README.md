# Cubic residue count characterization

Research prepared for LDJAI, November 29, 2026. LeftToSolve still lists OEIS A123365 as open. The unrestricted theorem remains unproved. No solution PR was submitted.

The strongest new Lean result is a reduction of hypothetical mixed three-prime solutions p q^a r^b, where p is 1 modulo 3 and q<r are 2 modulo 3. For q>1344, only (2,2), (3,3), (3,5), (5,3) and (5,5) can occur as (a,b). For all q≥5, Lean gives a≤18 and b≤12. The reduction does not assume an upper bound on any prime. The exact computer search is described separately in RESULTS.md.

Lean also proves that every positive even square fails the equation, that an odd prime congruent to 2 modulo 3 cannot occur to an exponent congruent to 1 modulo 3, and that among all positive multiples of 13 having at most three distinct prime factors, exactly 13 satisfies the equation.

* **RESULTS.md** gives the mathematical arguments, including a finiteness consequence for bounded support.
* **lean/** contains the audited proofs. Run verify.sh inside the pinned Mathlib environment (commit 0df444a360eaa60ab8c11dca51a86af692955474, Lean 4.33.1).
* **computation/** contains the exact search programs. The main three-prime search runs with python ThreePrimeSearch.py 100000 and requires SymPy.

The work builds on previous contributions by sturdy4days, Aryan-Poonacha and joaquimmj. divmxnd0x formalized the upstream statement. The prerequisite in lean/CubeCounts.lean differs from the cited source only by removal of its broad Mathlib import.

[LeftToSolve problem](https://lefttosolve.com/p/oeis-a123365) · [Original OEIS entry](https://oeis.org/A123365) · [Prior Lean development](https://github.com/sturdy4days/open-math-agents/blob/09c33e525b9ca8d63b2097c01a37b6ffc88973ed/research/A123365/CubeCounts.lean)
