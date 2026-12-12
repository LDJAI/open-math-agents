# Same-parity betrothed numbers

**Partial progress, 12 December 2026.** The original existence question remains open in this work. No solution file is staged.

## Target

[Left to Solve](https://lefttosolve.com/p/BetrothedNumbers.same_parity_betrothed) uses [the Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/BetrothedNumbers.lean). The upstream file has SHA-256 `7a360f41fc2c13289cdca3f3a5c775c2421cc71d042eddb26ab126bd47956f35`. This is the quasi-amicable pair problem studied by P. Hagis Jr. and G. Lord, *Quasi-Amicable Numbers*, Mathematics of Computation 31 (1977), 608–611. See also Sándor and Crstici, *Handbook of Number Theory II*, chapter 1, equations (68)–(71).

Do distinct natural numbers of the same parity satisfy
$$\sigma(m)=\sigma(n)=m+n+1?$$
Here $\sigma$ sums all positive divisors. Zero cannot occur because $\sigma(0)=0$ in Mathlib. Equal inputs would pose the separate quasiperfect number question.

## Checked reduction

Partial.lean copies the two fields of the source predicate and puts the exact existential proposition on the left of `exactReduction`. It uses selective Mathlib imports, without importing the open conjecture. After ordering $m<n$, the following alternatives are exhaustive.

* Both numbers are squares of the same parity. If even, neither is divisible by 3.
* $18\mid m$ and $n=2v^2$ with $v$ odd and $3\nmid v$.

Both branches retain both exact divisor-sum equations and exclude prime powers on either side. Each branch implies the original proposition. Deciding whether **either** branch is inhabited remains the missing step.

### How the restrictions arise

1. Both sums are odd. Multiplicativity and the parity of a geometric sum force each number to be a power of two times an odd square. This classical observation also underlies earlier computational searches.
2. Write $n=2^b v^2$. For $p>1$ dividing $v$, the divisors $v^2$ and $v^2/p$ give $\sigma(v^2)\ge v^2+v^2/p$. As $m+1<n$, multiplying by $2^{b+1}-1$ gives $p>2^{b+1}-1$. Oddness sharpens this to $p>2^{b+1}$.
3. If either exponent of two is odd, the common sum is divisible by 3. Both numbers are then even. The preceding inequality excludes $3\mid v$. Comparing residues modulo 3 forces $b$ odd and the smaller odd square root divisible by 3. Thus $18\mid m$.
4. If $b\ge3$, divisors 18 and 8 respectively force the common sum to be at least $39m/18$ and $15n/8$. Indeed $d\mid x$ gives $\sigma(x)/x\ge\sigma(d)/d$ by multiplying each divisor of $d$ by $x/d$. These bounds give $m\le90$. None of the five positive multiples of 18 in range yields a partner divisible by 8. This leaves $b=1$.
5. Two even squares, one divisible by 3, have divisors 36 and 4. The bounds $91m/36$ and $7n/4$ contradict the equations for positive multiples of those divisors, in either order.
6. A prime power $p^e$ with $e\ge2$ forces the partner to be divisible by $p$ exactly once. This contradicts the odd square factor for odd $p$. A power of two must be the larger member, and the two branches rule it out. Exponents zero and one fail directly.

## Two independent searches

The C++ results are computational evidence outside Lean. Both programs check integer arithmetic, with assertions enabled. Neither search supplies an unbounded conclusion.

* **Forward**, in search.cpp. Factor odd $u$ with a sieve and enumerate $m=2^a u^2\le10^{18}$. Compute $n=\sigma(m)-m-1$ and require $n>m$, equal parity and square odd part. Of 1,707,106,781 inputs, nine survived. Trial division checked both divisor sums on each survivor. Zero pairs passed.
* **Reverse**, in reverse.cpp. A segmented sieve enumerates possible larger members through $16\cdot10^{18}$ using the two branches. For $n$ an even square skip multiples of 3 and exclude $3\mid m$. For $n=2v^2$ require $18\mid m$. Calculate $m=\sigma(n)-n-1$, test ordering, parity and square shape, then verify by trial division. Of 4,276,142,375 inputs, 98 reached that last check. Zero pairs passed.

The two bounds refer to different members. The second bound cannot be quoted as a bound on the smaller member. The count in each program is the number of inputs after its enumeration restrictions.

## Why a fixed modulus cannot settle the odd square case by itself

The theorem `localFalsePositives` supplies arbitrarily large distinct odd squares $m<n$, each with at least two prime factors, satisfying **both** target equations modulo any prescribed $k>0$, yet failing exact equality. Choose odd primes $r<p<q$, all congruent to 1 modulo $k$ and beyond the desired bound. Set
$$m=p^2 r^{2k},\qquad n=q^2 r^{2k}.$$
Both numbers are 1 modulo $k$. Their divisor sums are each congruent to $3(2k+1)\equiv3$, as is $m+n+1$. Their exact divisor sums differ since $p^2+p+1<q^2+q+1$ and the other factor is common. This works simultaneously for any finite list of fixed moduli by using their product. Further restrictions such as abundance or moduli depending on the input could still help.

## Reproduction

The reduction follows the approach of reusing established lemmas for each independent obligation. In particular, Mathlib provides the prime-power induction, multiplicativity and the supply of primes congruent to 1. The earlier LTS search by scootermi motivated the forward enumeration. The reverse enumeration uses the extra restrictions proved here. No priority claim is made for these restrictions or bounds.

With Lean 4.33.1 in the Mathlib environment of the pinned Formal Conjectures checkout, and GCC with 128-bit integer support, run

```sh
lake env lean -DwarningAsError=true Partial.lean
g++ -O3 -std=c++17 search.cpp -o search && ./search
g++ -O3 -std=c++17 reverse.cpp -o reverse && ./reverse
```

The forward sieve uses approximately 1 GB. Keep assertions enabled. The Lean axiom printout and the programs' standard output are included. The open theorem itself has no proof or disproof here.
