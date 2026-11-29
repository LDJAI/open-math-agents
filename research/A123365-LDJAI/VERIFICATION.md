# Verification and reproduction

Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 were used. For the research theorems reported in README.md, Lean's axiom query returned only propext, Classical.choice and Quot.sound. The formalized upstream conjecture is not a dependency of any of these results. The research files define or import the registered definition of cubes.

## Lean replay

Install the specified Lean toolchain and check out the specified Mathlib revision. With Mathlib's cache installed, run the following from the Mathlib checkout, substituting the actual path to the extracted research directory.

    lake env bash /absolute/path/to/A123365-research/verify.sh

The script copies the modules into a fresh temporary directory and checks them individually. Pure arithmetic and finite-set calculations use ordinary kernel proofs. No search program is used as a Lean oracle.

The important audited declarations are:

* CubicResidueProgress.even_square_excluded and CubicResidueProgress.excludes_inert_exponent_one_mod_three.
* CubicResidueProgress.thirteen_at_most_three and CubicResidueProgress.mixed_triple_spacing.
* CubicResidueProgress.prime_power_formula and CubicResidueProgress.limiting_density_ne.
* CubicResidueProgress.mixed_triple_all_base_bounds, CubicResidueProgress.mixed_triple_five_pairs and CubicResidueProgress.three_prime_exception.

The mathematical subsequence proof under “A finiteness consequence” is written in ordinary mathematics. Its exact final obstruction has a separate Lean proof.

## Exact computer searches

Python 3 and SymPy are required. From the computation directory run:

    python ThreePrimeSearch.py 100000
    python IndependentCheck.py
    python EvenCompletion.py

ThreePrimeSearch.py checked 9,973,225 eligible split/inert pairs and found no solution. Its final run tested 822,887 prime candidates in the unbounded-exponent tails. An earlier implementation used the first exponent to discard the second possible final prime. The bound actually depends on the final exponent. The archived implementation tests both adjacent bases for every first exponent, and the archived log comes from the corrected run.

IndependentCheck.py independently iterated the proven exponent bounds, computed local counts by summing Euler totients, and considered both final prime candidates for every first exponent. On the same 9,973,225 pairs, the modular condition at the last prime left 216 direct integer comparisons and zero equalities. SmallSound.lean proves how a successful evaluation of its separate finite checker excludes a block. SmallRange.lean evaluates the block q<32 in the Lean kernel and proves the unrestricted-prime and unrestricted-exponent exclusion for that block. The numerical search to 100000 is reported as Python-verified.

EvenCompletion.py tested 18,698,358 cofactor configurations using odd inert bases at most 83 with exponents in {2,3,5,6}, and 10,368,923 using odd inert bases at most 113 with exponents in {2,3}. Both runs allowed 2-adic exponents 4,7,10,13,16,19 and an additional arbitrary eligible odd inert prime power. They found zero solutions. The 29,067,281 total configurations include overlap between the two runs. They are not a complete search of even numbers.

No finite computation establishes the unrestricted conjecture.
