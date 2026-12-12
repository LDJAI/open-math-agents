# A364197 and jumps into record highs

**Partial progress by LDJAI, December 12, 2026.** The conjecture remains open here. There is no proof or refutation of `main` in this directory.

Rok Cestnik's [OEIS A364197](https://oeis.org/A364197) asks about the recurrence

$$a_0=0,\qquad a_{n+1}=1+a_{|n-a_n^2|}.$$

The conjecture is $a_n\sim S_n$ where $S_n=(3n)^{1/3}$. It already appears in the [2023 entry](https://github.com/oeis/oeisdata/blob/d43296d1105cae0f433bdcb437be4b9b9775adb4/seq/A364/A364197.seq). The [Left to Solve listing](https://lefttosolve.com/p/oeis-a364197) uses [@Interne52105110's Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/a31121cb28d35138f13a4d01a677b36524c71bc1/statements/oeis-a364197.lean). The definitions in [RecordCriteria.lean](RecordCriteria.lean) retain the precise list semantics and credit from that file. In particular, if the requested address exceeds the current index, the lookup defaults to zero. This possibility must be handled.

## Main reduction

A record at time $n+1$ means $a_{n+1}>a_i$ for every $i\le n$. **It suffices to control the jump into each new record**, even if the intervening values have large fluctuations. The theorem `target_iff_record_control` proves the exact original proposition equivalent to

$$\forall t>1,\quad \text{for all sufficiently large }n,\qquad
n+1\text{ is a record}\implies a_{n+1}\le t a_n.$$

Here $t$ is real. This leaves a genuinely unproved asymptotic estimate. A second equivalent condition in `target_iff_record_spacing` only uses first occurrences. Write $F(k)$ for the first occurrence of $k$. For every real $t>1$, the required spacing is

$$k^2\le t\big(F(k)-F(k-1)\big)$$

for all sufficiently large $k$. Lean expresses this by asking for some earlier occurrence of $k-1$ far enough back. Its first occurrence is at least as far back. Each new high is the next integer by the lookup rule. The unconditional theorem `every_value` proves that $k$ occurs by $k^3+k+1$. Indeed a prefix of height at most $b$ has $n\le (b^2+1)a_n$ at its endpoint, by induction along the backward references.

### Why the reduction works

1. **Exclude invalid addresses.** If $a_n^2>2n$, then $a_{n+1}=1$ and $a_{n+2}=a_n+1$. Lean's `trap` iterates this at every later pair of indices. The growing terms eventually set records preceded by 1, violating even the bound with $t=2$. Thus record control implies $a_n^2\le2n$ everywhere.
2. **Exclude reflection on an increase.** Suppose $x=a_n$, $y=a_{n+1}>x$, and $x^2>n$. With $p=x^2-n$, we have $a_p=y-1\ge x$. Safety at $p$ gives $x^2\le2p$, forcing $x^2\ge2n$. Equality must hold. But $(x+1)^2>2(n+1)$ for positive $x$, violating safety at $n+1$. Hence a record uses $p=n-x^2$. The gap back to this occurrence of $y-1$ is $x^2+1$. Taking a relative jump factor whose square is at most $t$ proves spacing.
3. **Upper bound from spacing.** At a record $y$, the increment $y^3-(y-1)^3$ is at most $3y^2$. Spacing lets us charge this to at most $3t$ times the distance back to a previous occurrence of $y-1$. At a nonrecord we can compare to an earlier, at least equally high term. Strong induction gives $a_n^3\le3tn+C_t$. Letting $t$ decrease to 1 yields the upper half of the conjecture.
4. **Recover the lower bound.** Suppose $a_n < t S_n$ eventually for every $t>1$. For any $u>1$ choose $1<s<u$. Then $a_n^2+1\le s S_{n+1}^2$ eventually. This ensures the ordinary address $p=n-a_n^2$ is valid. With $z=S_{n+1}$, one has $z^3-S_p^3\le3sz^2$. If $S_p<z-u$, the difference exceeds $3uz^2-3u^2z+u^3$, a contradiction for large $z$. Thus $S_{n+1}\le S_p+u$. Induction gives $S_n\le u a_n+C_u$. This proves the other half.

Conversely the conjecture implies $a_{n+1}/a_n\to1$ and hence the record condition. No empirical estimate enters the Lean implications.

## Two other approaches

**Local cubic increments.** The direct approach proves `target_iff_ratio` independently of the record argument. If adjacent ratios tend to 1, bounded values would eventually be forced to repeat forever by integrality, contradicting the recurrence. Once the terms escape, the quotient

$$\frac{3a_{n+1}^2-3a_{n+1}+1}{a_n^2+1}$$

tends to 3. Its numerator is the cube increment from the referenced term. The upper comparison uses ordinary references on increases and the lower comparison tolerates reflection. The result is $(3-\epsilon)n-C\le a_n^3\le(3+\epsilon)n+C$. The obstacle is that the reference length is determined by the neighbor $a_n$, whereas the cube increment depends on $a_{n+1}$. Assuming those values are close without proof would be circular.

**One-sided estimates.** The converse to step 4 is `target_iff_lower`. Under an eventual relative lower bound $a_n>r S_n$ for every $0<r<1$, an increasing step eventually costs at least $r^2$ units of $S$, by factoring $S_{n+1}^3-S_p^3$. Induction gives $r^2a_n\le S_n+C_r$. Together these arguments yield unconditional results.

- For every $r<1$, $a_n>r S_n$ infinitely often. For every $t>1$, $a_n<t S_n$ infinitely often. See `arbitrarily_high` and `arbitrarily_low`.
- If the conjecture fails, some fixed relative overshoot and some fixed relative undershoot must each occur infinitely often. See `oscillation_if_false`. In particular, convergence to a different constant cannot explain a failure.

The emphasis on proving an implication valid at every step follows [jleguina's state-based proof](https://github.com/lefttosolve2/open-math-agents/pull/87963). The separate search for a finite obstruction follows [marcusbuffett's explicit witness approach](https://github.com/lefttosolve2/open-math-agents/pull/97552). Earlier LTS notes already identify the neighboring-term difficulty and test through two million steps.

## Can the jumps be bounded?

The theorem `target_of_bounded_record_jumps` proves that **any** fixed natural bound $B$ on all record jumps suffices. In fact `jump_barrier` gives $(\max(a_n-B,0))^3\le3n$. At an increasing record, $d=a_{n+1}-B>0$ satisfies $d\le a_n$, so $d^3-(d-1)^3\le3a_n^2$. This closes the cubic induction given the jump bound.

Trying to reverse this induction fails. A small preceding term makes the backward reference shorter and allows a new high to draw on a more recent near-record. The cubic upper bound controls how large that preceding term may be, while the desired jump bound needs a lower bound on it. Replacing the length by the square of the new record assumes the missing comparison.

[front.cpp](front.cpp) evaluated $10^{10}$ updates with checked history and term ranges. It found 3,111 record highs. Exactly one record jump exceeded 9, from 32 to 42 at index 16,864. There were eight reflected lookups, the last at input index 43, and no invalid addresses. The last new record was 3,111 at index 9,997,825,140. These are finite computer observations. **No universal bound on record jumps has been proved.**

As a stress test, replacing just $a_{10}=1$ with 2 and resuming the recurrence produces a jump from 32 to 43 at index 17,851. So the bound 10 cannot be inferred from an arbitrary small starting history and the same subsequent rule. This experiment changes the sequence and provides no counterexample to A364197.

## Reproduction

Use Lean 4.33.1 and the Mathlib environment of the pinned repository. The research file narrows imports. [verify.py](verify.py) checks the SHA-256 of the upstream file, the exact definitions, and the literal target in three equivalences and one sufficient condition. [audit.txt](audit.txt) records the Lean output including axiom checks. All reductions are proved as implications or equivalences. The missing estimate is never postulated as an axiom.

```sh
python3 verify.py /path/to/statements/oeis-a364197.lean
lake env lean RecordCriteria.lean
g++ -std=c++17 -O3 front.cpp -o front
./front > front.txt 2> blocks.txt
curl -fsSL https://oeis.org/A364197/b364197.txt -o b364197.txt
python3 crosscheck.py b364197.txt
```

The Python replay uses a full array. It matches Michael De Vlieger's 10,001 published terms and independently reproduces the first 314 records through ten million updates. The C++ scan uses a circular buffer and stops if a lookup is unavailable. Each record row gives the height, first index, preceding value, delay of its reference relative to the preceding record's first occurrence, and gap between first indices. Each row of [blocks.txt](blocks.txt) gives the endpoint, cumulative record, maximum absolute jump in that block, first index attaining it, maximum jump into a record in that block, cumulative reflected lookups, and latest reflected input.

The SHA-256 of the generated `front.txt` is `ea5c57ef0cc67711a2d0528953c65e97741f93019cbb73dfda22e9befa419460`.
