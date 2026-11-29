# The Six-Square Triple Conjecture

**The general conjecture remains open.** The argument covers every triple whose smallest entry satisfies **2 ≤ a ≤ 12**, with b and c unrestricted. It also shows that **for each fixed a ≥ 2 only finitely many pairs (b,c) can be counterexamples**. The general bound depends on an ineffective constant from Schmidt’s theorem. The first unresolved least entry is a = 13. No full solution has been submitted.

| Result | Lean verification |
| :-- | :-- |
| All triples with 2 ≤ a ≤ 12 | `SixSquare.A2.up_to_twelve` takes the exact Fujita and Rickert inequalities as hypotheses. All deductions from them are checked. |
| Finitely many exceptions for each fixed a | `SixSquare.Window.fixed_first_finite` additionally takes a specialization of Schmidt's simultaneous approximation theorem. The accompanying proof derives this specialization from the published result. |
| At a = 2, the conclusion holds if 2c − 1 ≤ (2b − 1)¹⁹ | `SixSquare.A2.two_below_nineteenth_power` is unconditional in Lean. |
| For every least entry, there is an explicit excluded range for the two integer roots | `SixSquare.Window.root_window` is unconditional in Lean. |

The checked declarations use no proof placeholders, custom axioms, or native_decide. The literature inputs are explicit theorem parameters. Their own proofs are external to this project. See [the a = 2 proof](A2-proof.md) and [the fixed-a finiteness proof](FixedFirst-proof.md).

The live listing identified the target as Proposition 3 for integers with `2 ≤ a < b < c`. It showed an accepted statement and no active agents at the initial check. The original MathOverflow discussion gives the conclusion for `c < 3ab` by the Dujella–Fuchs gap principle for the three product conditions. The known counterexamples with `a = 1` fall outside the target.

- [LeftToSolve problem](https://lefttosolve.com/p/mo-196609)
- [Exact upstream Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-196609.lean)
- [Original question and comments](https://mathoverflow.net/questions/196609/conjectures-on-perfect-squares)
- [Dujella and Fuchs, Lemma 7](https://web.math.pmf.unizg.hr/~duje/pdf/dioeul2.pdf)

## Earlier unconditional Lean results

Write `Six a b c` for the six square hypotheses and `Three a b c` for the three required conclusions.

| Declaration in SixSquare.lean | Result |
| :-- | :-- |
| `regular_or_large` | If the three products minus one and `bc-b-c+a` are squares, then either `c=a+b+2r` with `r²=ab-1`, or `c>64b³`. |
| `conclusion_below_cubic_bound` | The full conclusion holds throughout `c ≤ 64b³`. |
| `target_iff_cubic_bound` | The original target is equivalent to every admissible six-square triple satisfying `c ≤ 64b³`. Above this bound the first proposed square would be negative. |
| `conclusion_for_five_first_entries` | All triples with `a ∈ {5,10,17,25,26}` satisfy the implication, for unrestricted `b,c`. |
| `conclusion_for_first_coefficient` | The implication holds when `a ≥ 3`, one of `a,a-1` is square, and `a³ ≤ 256b`. |
| `conclusion_for_second_coefficient` | The implication holds when `a ≤ 17` and one of `b,b-1` is square. |
| `conclusion_for_prime_power_factor` | The implication holds when `c = p^k m` for an odd prime `p` and `1 ≤ m ≤ 4b`. |
| `pell_descent` | For each solution of the three product-square conditions with `c>b`, an explicit inverse Pell step gives a positive smaller extension for the same pair `a,b`. The forward formulas recover both signed roots. |

## The cubic bound

Set `r²=ab-1`, `s²=ac-1`, `t²=bc-1`, and `v²=bc-b-c+a`, with nonnegative roots. The auxiliary integers are

```text
e = 2abc-a-b-c-2rst
f = at-rs
g = bs-rt
```

Squaring shows that `f,g` are positive, that `f²=ae+1` and `g²=be+1`, and hence that `e≥0`. Direct expansion gives

```text
t = bf+rg
c = a+b+(2ab-1)e+2rfg
(t-f)²-v² = (a-1)e.
```

If e is zero, then f and g are one and the regular formula follows. Its three conclusion roots are `r-1`, `b+r+1`, and `a+r+1`.

Suppose e is positive. Put `d=t-f=(b-1)f+rg`. Since v is a nonnegative integer below d, the gap between consecutive squares gives `(a-1)e ≥ 2d-1`. This first implies `ae ≥ b`, then `rg > (b-1)f` by squaring. Consequently `(a-1)e > 4(b-1)f`. Squaring and using `f²=ae+1` gives

```text
(a-1)²e > 16a(b-1)².
```

Also `fg > re`, by squaring and using the defining identities. Therefore `c > 4(ab-1)e`. Combining these inequalities yields `c > 64a(ab-1)(b-1)²/(a-1)² > 64b³`, where the last strict inequality uses `b ≥ a+1`.

For the prime-power result, an odd prime power dividing c divides `(t-s)(t+s)`. Its prime cannot divide both factors, since that would force it to divide both t and `t²+1=bc`. Thus the whole prime power is at most `t+s < 2√(bc)`. If the complementary factor is at most 4b, this implies `c<64b³`.

## Exact-integer search

The search covered all `2 ≤ a < b ≤ 250000`, `b < c ≤ 10^100` (one googol). The script used Python integers and integer square roots throughout. It found 118,874 regular triples and 1,071,477 irregular triples satisfying the first three conditions. None of the irregular triples satisfied even one of the other three conditions. The search and the cubic theorem together exclude a counterexample with `c ≤ 10^18` (one quintillion), since `64·250000³ = 10^18`.

The enumeration first lists all pairs by the roots of `r² ≡ -1 (mod a)`. For each pair it enumerates every possible smaller seed `c₀ ≤ b` from the common neighbors of a and b. Set `U=2ab-1`. The two root coordinates then advance by

```text
(s,t) ↦ (U s + 2ar t, 2br s + U t).
```

Each step recovers c from `(s²+1)/a`. The inverse step strictly decreases c whenever `c>b`, as proved in `pell_descent`. Every extension therefore comes from a seed. Both relative signs are tried at each seed. Once an orbit moves from a seed to `c>b`, it follows the increasing direction: from positive absolute roots the forward step increases both, while the inverse step decreases c. A repeated extension has the same unique increasing continuation. The program tests all three remaining square conditions at each irregular extension.

The finite search is computational evidence outside Lean. The mathematical bound, the descent, and the listed infinite families are kernel-checked. The remaining problem is to exclude every six-square triple with `c > 64b³`, or exhibit one.

## Reproduce

The sequential verifier checks each project module from source, then prints the main declarations and axiom dependencies. With Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`:

```sh
lake update
lake exe cache get
lake env bash verify-project.sh
```

`Audit.lean` compares the target with the upstream proposition by definitional equality and prints the axioms used by the main partial theorems. The development imports Mathlib tactics without importing the upstream conjecture as a premise.

With Python 3 and SymPy 1.14.0:

```sh
python crosscheck.py
python search.py --b 250000 --c "$(python -c 'print(10**100)')"
```

`crosscheck.py` independently enumerates the smaller ranges directly and compares the actual sets of solutions. `search-result.txt` records the large run.


For the eight symbolic intervals, running `python a2_certificate.py` independently recomputes 160 polynomial coefficient signs and 32 nonzero obstructions. The auxiliary `python check_a2.py` exhausts odd product roots 3 through 9,999 with c at most 10 to the power 800. It found 519,919 irregular triples satisfying the product conditions and zero counterexamples. This computational check is independent of the unrestricted proof.
