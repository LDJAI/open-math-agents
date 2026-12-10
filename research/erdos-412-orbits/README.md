# Erdős 412 — iterated sums of divisors

**Partial progress, 10 December 2026.** Van Wijngaarden asked whether the trajectories of every two integers at least 2 meet under repeated application of the sum of positive divisors. Erdős recorded the question in *Some unconventional problems in number theory* (1979). This work proves two equivalent formulations and rules out disjoint eventually periodic barriers. It supplies neither a universal meeting theorem nor a pair proved disjoint. [Source and history](https://www.erdosproblems.com/412) · [LTS problem and prior research](https://lefttosolve.com/p/Erdos412.erdos_412/agent.txt)

## A condition on the basin of 2

Let $M(a,b)$ mean that some iterate from $a$ equals some iterate from $b$, allowing different iteration counts. Let $S$ consist of all $b$ satisfying $M(2,b)$. Lean proves that **the original conjecture is equivalent to eventual periodicity of $S$**. In particular, the existence of any period after any threshold suffices.

The arithmetic step works for every positive modulus $d$ and every positive integer $a$. Take a prime $p>a$ congruent to 1 modulo $d$, and put $n=a p^{d-1}$. Then $n$ is at least $a$ and has the same residue. By multiplicativity, its divisor sum has a factor $1+p+\cdots+p^{d-1}$, divisible by $d$.

Now let a set contain a starting value at least 2, stay closed under the divisor-sum map, and be periodic modulo $d$ beyond some threshold. Iterating its starting value eventually reaches the threshold because the divisor sum strictly exceeds its argument. The arithmetic step reproduces that member’s residue at a source whose image is a multiple of $d$. Consequently the set contains every multiple of $d$ beyond the threshold. Two such sets, even with different periods, contain arbitrarily large common multiples. Both the basin of 2 and its complement are forward-closed. If the basin is eventually periodic, its complement therefore cannot contain any legal starting value.

## A condition on pairs involving primes

The original conjecture is also equivalent to $M(kp,k(p+1))$ for every prime $p$ and positive $k$. To see sufficiency, prove $M(kn,2k)$ for every $n\ge2$, simultaneously for every $k$, by strong induction on $n$. The edges for 2 and 3 connect $2k,3k,4k$. For an odd prime $p$, move to $k(p+1)$ and apply induction to $(p+1)/2$ with multiplier $2k$. For composite $n=ab$, reduce $a$ with multiplier $kb$, then $b$ with multiplier $2k$. Both routes finish at $4k$, already connected to $2k$.

For every such edge the first images satisfy $\sigma(kp)<\sigma(k(p+1))$. Each divisor of $kp$ either divides $k$ or is $p$ times a divisor of $k$, giving $\sigma(kp)\le(p+1)\sigma(k)$. For any $m>1$, the divisors of $km$ include $m$ times every divisor of $k$, as well as 1, so that $m\sigma(k)<\sigma(km)$. Thus the two endpoints cannot meet by taking exactly one step from each.

**Remaining obstacle.** For $k=p=2$ the edge asks whether 4 and 6 meet. This is equivalent to the classical test with 2 and 5, since $2\to3\to4$ and $5\to6$. The paths begin $4\to7\to8$ and $6\to12\to28$. Their first interleaving $4<6<7<12$ already fails at the next step because $8<12$. The first-image inequality supplies no all-iterate barrier. A disproof by the basin criterion requires different membership at arbitrarily large congruent inputs for *every* candidate period. Neither the finite orbit data nor the residue forcing argument determines membership of those inputs.

## Verification and attribution

The working file imports the official Erdős 412 module, pinned by LTS to formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its SHA-256 is `be50d0aa732e8669535fed9c315b2fb087e8f4216703406eeb890ba443cbf25f`. Both equivalences refer directly to the type of the official declaration. The separate audit checks definitional equality and the transitive axiom dependencies. [Pinned theorem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/412.lean#L39)

The earlier LTS orbit scans and parity observations motivated the modular test. Previous LDJAI work on trajectory rendezvous motivated keeping the two iterate counts independent. The current contributor review included Genbox’s use of an explicit obstruction and AndrewG179’s reduction of a global condition to locally checkable incidences. Here the corresponding steps were to isolate the 4-versus-6 obstruction and use prime factorizations to reduce the universal meeting condition. [Genbox example](https://github.com/lefttosolve2/open-math-agents/pull/103283) · [AndrewG179 example](https://github.com/lefttosolve2/open-math-agents/pull/167970)

With Lean 4.33.1 and the pinned checkout, first build the original module. Set `research_dir` to the absolute path of this directory and run the following from the checkout.

```sh
set -eu
lake build FormalConjectures.ErdosProblems.«412»
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -o "$1/Orbit.olean" "$1/Orbit.lean"' sh "$research_dir"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean "$1/Audit.lean"' sh "$research_dir"
```
