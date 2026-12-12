# Growth of transducer cores

**Partial progress by LDJAI.** The universal conjecture remains open here. This directory is for research, outside the submission paths.

- [Olukoya, The core growth of strongly synchronizing transducers, Conjecture 3.10](https://arxiv.org/abs/2004.00516v1)
- [LTS problem](https://lefttosolve.com/p/arxiv-2004.00516) and [the pinned statement by @romechenko](https://github.com/lefttosolve2/open-math-agents/blob/2b78c505fe0301560670e64034dcde47fe18e420/statements/arxiv-2004.00516.lean) (Git blob `3e1dfe648fc6c96e585a54002b8a12797b75d094`).

Write $s_m$ for the number of distinct finite-word actions of forced states of the $m$-fold cascade. A word forces a state if every starting state reaches it. We assume bijective letter outputs at each state, synchronization by every sufficiently long word, all states forced, and infinite order in the sense of the pinned file. The two goals are $s_m \ge m$ at **every** power and $s_m \ge c b^m$ for some $c>0,b>1$ independent of $m$.

## What Lean establishes

### No repeated action between different powers

`distinctPowers` separates even arbitrary starting states of different powers. If two actions agree, split the longer cascade into a copy of the shorter one followed by the excess power. Feed a common prefix long enough to synchronize the two short machines. Their suffix maps now coincide and are onto, so the excess machine acts identically from its new state. Following a forcing word from that state shows that every forced state of the excess power acts identically. This contradicts infinite order.

For fixed $B$, encode an action in a core of size at most $B$ by a marked transition and output table with at most $B$ states. Forced states stay forced after each letter. Taking a representative of each action gives a table that computes the original action on all words. Consequently `fewSmall` bounds the number of positive $m$ with $s_m \le B$ by the cardinality of the finite type `Code n B`. Thus `escape` proves $s_m \to \infty$. This counting argument controls the number of exceptions, leaving their positions unknown.

### Two sufficient conditions for the full bounds

1. **Backwards decoding.** From state $q$, decode an output word $w$ uniquely and write $D_w(q)$ for the resulting state. Suppose a language contains a word of each even length, and each word in it has $d$ choices of starting state with distinct $D_w$ endpoints whose decodings stay in the language. Unwinding a cascade gives $d^m$ distinct endpoints. Use a word twice the synchronization length of the power. Its midpoint states are forced. Equal midpoint actions would decode the second half identically and synchronize to the same endpoint. This proves $s_m \ge d^m$ in `languageLower`. In particular, if no output word merges all inverse states, use all words and $d=2$ (`noInverseReset`).
2. **Forward propagation.** Use an irreflexive relation containing both orientations of some letter pair. Assume that a related difference followed by a common suffix of length $t+k$ always becomes a related difference followed by a common suffix of length $t$, for fixed $k>0$. Encode all binary histories of length $mk$ and append identical padding of length $mk$. Their last difference propagates into the output on the padding, distinguishing the states reached after the histories. Starting at a forced state ensures these states are forced. This proves $s_m \ge 2^{mk}$ in `propagationLower`.

`exactReduction` has the original proposition verbatim on the left. The right restricts to machines admitting an inverse reset word and neither of the two certificates. The remaining problem is to prove both bounds there, or to exhibit such an infinite-order machine violating one of them.

### A quantitative reduction

`submult` proves $s_{k+m} \le s_k s_m$. A long prefix ending in a forcing word realizes each forced action as a composition of two forced actions. Both component prefixes are long enough because output length equals input length.

`tightRate` removes the constant without decreasing the base. If $s_m < b^m$, then $c b^{mj} \le s_{mj} \le s_m^j$ fails for large $j$. Thus any witness $c,b$ yields $s_m \ge b^m$ for all $m$. The quadratic terms in the binomial expansion now give `finiteTest`. Once the exponential estimate is known, the pointwise inequality only needs checking for

$$
(m-1)(b-1)^2 < 2.
$$

This still requires a positive exponential rate and control of the finite initial segment for each machine.

## A family that escapes both certificates

The following argument is on paper. The Python checks below test its formula independently.

For any period $p \ge 2$, letters are pairs $(a,x)$ of a clock in $\mathbb Z/p$ and a bit. The state stores the previous letter $(u,y)$ and the next state is the current input. Emit

$$
(a+1,\ x \oplus [u=a=0]y).
$$

Every row is a permutation and one input forces any prescribed state. An output with clock 2 modulo $p$ forces its decoded input because the input clock is 1. This gives an inverse reset word. For each input clock $a$, let $r_a$ count the times $0 \le j<m$ with $a+j=0$ modulo $p$. Then

$$
s_m=1+\sum_a (2^{r_a}-1).
$$

**Proof.** Histories can be extended on the left to length greater than $m$ without changing a forced state. The first $m$ positions absorb any initial boundary effects since one iteration looks back at most one position. Boundaries between distinct clocks never move. On a constant-clock run with initial clock $a$, the data update is $I+D$ precisely $r_a$ times, where $D$ takes the previous bit within that run and inserts zero at the start. All other steps leave data unchanged. Thus the interior rule is $(I+D)^{r_a}$ over the binary field. The same computation near the history cut holds if a long run extends left beyond the history, since no bit farther than $m$ away matters.

Past data can affect only the first continuation run and only if its clock matches the final history clock. For clock $a$ the memory is the last $r_a$ bits of the terminal run, padded on the left by zeros. Every such vector occurs. Its effect on the first $r_a$ continuation bits of that same clock is triangular with ones on the diagonal, by the coefficient of $D^{r_a}$. Thus different vectors give different actions. Nonzero effects for distinct clocks are distinguished by continuing with just one of the clocks. The zero vectors all give one common action, proving the formula.

If $p$ does not divide $m$, the clock changes. At positive multiples of $p$, the formula gives more than one action, so at least one forced action is nonidentity. This proves infinite order. Since $\sum r_a=m$ and $2^r-1 \ge r$, we have $s_m \ge m+1$ with equality up to $m=p$. Also $2^{m/p} \le s_m \le p 2^{\lceil m/p\rceil}$, so the growth base tends to 1 as the period grows. Already $s_2=3$ rules out both certificates, each of which implies $s_2 \ge 4$. Thus the strategy of deriving one of them universally is false. This family satisfies the conjecture itself.

## Counterexample search

`search.py` enumerates all $24^4$ four-letter machines whose next state is the input letter and whose output rows are permutations. The inverse pair graph leaves 2,160 with strongly synchronizing inverse. At power $m$ the cascade synchronizes after $m$ letters. Starting from the state forced by $m$ zeros, breadth-first traversal gives the entire forced core, since any forcing word works from that state. Repeated refinement by output and successor classes minimizes the action table.

- Search through power 12, stopping at identity, more than 128 actions, or a nonidentity dip $s_m<m$. All 164 dips reached identity by power 6 on replay.
- Seeded sampling generated 1,200 inverse-synchronizing tables for each alphabet size 5 through 10, allowing repeats. Stop at identity, more than 80 actions, or power 27. Of 7,200 samples, 98 reached identity after a dip and 33 before any dip. Seven more dips reached identity by power 60 on replay. The remaining 7,062 cutoffs are inconclusive.
- A separate test matches the clock formula for periods 2 through 8 and powers 1 through 14. These machines have inverse reset words but their inverses need not synchronize on every long word.

A second search in `binary.py` uses the last $r$ bits as state and toggles the current bit by an arbitrary Boolean function of the state. It tests all truth tables at each radius 1 through 4, including 65,536 at radius 4. The power-$m$ synchronization length is at most $rm$. Stop at identity, more than 128 actions, or power 50. At each radius two constant rules reached identity and all remaining rules reached a cutoff without an observed dip. Shorter-memory rules recur at larger radii.

The searches cannot establish infinite order or rule out unseen dips. No counterexample was verified.

## Reproduction

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The standalone file uses individual Mathlib imports and copies the source definitions verbatim. Run separately from the original statement module to avoid duplicate declarations.

```sh
lake env lean -DwarningAsError=true Partial.lean
python3 search.py
python3 binary.py
```

See `axioms.txt`, `search.txt` and `binary.txt` for the outputs. No proof of the universal `main` is claimed.
