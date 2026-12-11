# Partial results on Kimberling's nonprime pair sums

Clark Kimberling asked in 2012 whether every term of A203529 is an integer. Let $c_1,c_2,\ldots=1,4,6,8,9,\ldots$ be the positive nonprimes in increasing order. Write

$$V_n=\prod_{i<j\le n}(c_i+c_j),\qquad D_n=\prod_{j=0}^{n-1}j!,$$

where $i\ge1$. The question is whether $D_n\mid V_n$ for every $n\ge1$. The registered Lean definitions are exactly these. The first three quotients are $1,5,175$. The source snapshot had SHA-256 `2ab4541396e2a0564ab74283d09ae00b64f2f007a5fb732ef53f62001e44a44e`. The unchanged Lean statement had SHA-256 `cf513f744a7c39a19e75b4e1265a42e0d7f0e1c403da72dcbb2efdba266d6256`. [Original conjecture](https://oeis.org/A203529) · [Numerator](https://oeis.org/A203527) · [LTS](https://lefttosolve.com/p/oeis-a203529) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/7b35a109a5e6cab1a616e6f54e9244bd2510ccf6/statements/oeis-a203529.lean)

## Lean results

* Every prefix $1\le n\le40$ satisfies the exact registered divisibility. The kernel checks both the table of positive nonprimes against `Nat.nth` and the finite products. [Prefix.lean](Prefix.lean)
* For all integers $q,k\ge0$ with $q\ge6k+7$, one has $q^k\mid V_{q+k}$. In particular, for a prime $p\ge6k+7$, the full $p$-part of $D_{p+k}$ divides $V_{p+k}$. [Boundary.lean](Boundary.lean)

For the second result, take $0\le t<k$. If $q$ is even, pair $2t+4$ with $q-(2t+4)$. Both are even and at least four, and the first is smaller. If $q$ is odd, pair $6t+9$ with $q-(6t+9)$. The first is an odd multiple of three and the second is even and at least four. Each pair consists of two different positive nonprimes below $q$, so both occur in the prefix. These are $k$ distinct unordered pairs. Their product contributes $q^k$. For $q=p$ prime, the factorials from $p!$ through $(p+k-1)!$ each contain exactly one factor of $p$, and earlier factorials contain none.

## Analytic reduction on paper

For a prime power $q=p^r$, let $C_q$ count unordered pairs of different positions in the prefix whose values sum to zero modulo $q$. Put $B_q=\sum_{j=0}^{n-1}\lfloor j/q\rfloor$. The exact difference of the two $p$-adic valuations is $\sum_{r\ge1}(C_{p^r}-B_{p^r})$. LTS reduction R1 already gives a sufficient bound at each power and proves the parity case. The work here concerns ranges where the actual bounds can be established. The two arguments below are paper proofs. [Prior LTS reduction](https://github.com/lefttosolve2/open-math-agents/blob/7b35a109a5e6cab1a616e6f54e9244bd2510ccf6/reductions/oeis-a203529.R1.lean)

### Small primes

Write $x=c_n$, $h=\pi(x)=x-n$, $A_a=\#\{i:c_i\equiv a\pmod q,\ 1\le i\le n\}$, and $d_a=A_a-n/q$. If $v=n\bmod q$ and $L=\sum_{2a=0}A_a$, then

$$2(C_q-B_q)=\sum_{a\bmod q}d_a d_{-a}+n-L-v(1-v/q).$$

Indeed, the ordered-pair count is $\sum A_aA_{-a}$. Subtracting $L$ removes the diagonal. Writing $n=qu+v$ also gives $B_q=q\binom u2+uv$.

Fix $B>0$. For $q\le(\log x)^B$, each class contains $x/q+O(1)$ integers up to $x$. In reduced classes, Siegel–Walfisz gives $h/\varphi(q)+O_{B,K}(x/(\log x)^K)$ primes, for any fixed $K$. In nonreduced classes at most one prime, $p$, occurs. Hence uniformly in these prime powers,

$$d_a=h\left(\frac1q-\frac{\mathbf1_{(a,q)=1}}{\varphi(q)}\right)+O_{B,K}\left(\frac{x}{(\log x)^K}\right).$$

The main vector is invariant under $a\mapsto-a$ and its squared norm is $h^2(1/\varphi(q)-1/q)=h^2/[q(p-1)]$. Its $\ell^1$ norm is at most $2h$. For $E=x/(\log x)^K$, the error after summation is $O_{B,K}(hE+qE^2+n+q)$. The prime number theorem gives $h\sim x/\log x$. Taking $K>4B+10$ makes the error uniformly little-oh of the main term, since $q(p-1)\le(\log x)^{2B}$. Thus all these moduli have positive surplus for sufficiently large $x$. [Siegel–Walfisz theorem and its uniformity](https://dms.umontreal.ca/~andrew/PDF/Pretentious010611.pdf)

This controls the **whole valuation** at small primes. Fix $A>0$ and choose $B>2A+2$. For $p\le(\log x)^A$ the surplus at $q=p$ alone is at least a constant times $x^2/(\log x)^{2A+2}$. Intermediate powers through $(\log x)^B$ have nonnegative surplus. The entire denominator tail above that cutoff is at most $n^2/(\log x)^B$, by summing the geometric series for $B_{p^r}\le n^2/(2p^r)$. Therefore $v_p(D_n)\le v_p(V_n)$ for all $p\le(\log x)^A$ when $x$ is sufficiently large in terms of $A$. This argument gives no numerical onset.

### Large primes by deleting the primes from an interval

This estimate uses no distribution theorem for primes in progressions. For $8\le q\le n$, write $x=tq+s$, $0\le s<q$. In the full interval $[1,x]$ there are at least

$$q\binom t2+t\lfloor(q-1)/2\rfloor+ts$$

complementary unordered pairs. Two different complete blocks give $q$ pairs. Each complete block gives $\lfloor(q-1)/2\rfloor$ internal pairs, and every point of the final partial block pairs with one point in each complete block. Deleting the $h$ primes destroys at most $h(t+1)$ pairs. Shortening the denominator sum from $x$ terms to $n$ removes at least $h\lfloor n/q\rfloor$. At $x$ terms its value was $q\binom t2+ts$. Together these estimates give

$$C_q-B_q\ge t\lfloor(q-1)/2\rfloor-h\big(t+1-\lfloor n/q\rfloor\big).$$

In particular $C_q\ge B_q$ whenever $n\ge32h$ and $q\ge16h^2/n$, still with $8\le q\le n$. The first term is at least $3tq/8\ge3x/16$, since $t\ge1$. The loss is at most $h(h/q+2)\le n/8$. For $q>n$ the denominator contributes zero. The prime number theorem gives $n\ge32h$ eventually. Thus for sufficiently large $n$ this argument controls the whole valuation for every prime $p\ge\max(8,16h^2/n)$.

### Remaining range

For every fixed $A>0$ and all sufficiently large $n$, any failure would have to occur at a prime

$$(\log c_n)^A < p < 16\pi(c_n)^2/n.$$

Neither estimate controls every prime in this interval. A proof needs a bound on the total deficit across the powers of each such prime. A deficit at one power could be covered by a surplus at another. The threshold for the small-prime argument is ineffective here, so the computational checks below do not bridge the gap.

## Counterexample search and failed approaches

The C++ search tests the necessary and sufficient valuation condition for every prefix through 200,000, at every possible denominator prime. For each $q=p^r$, appending $x$ adds exactly the previous count in residue class $-x$ to the numerator pair count. The denominator count increases by $\lfloor(n-1)/q\rfloor$. The code sums the differences over $r$ before testing the prime. It also checks individual prime-power surpluses. No valuation deficit or individual power deficit appeared. A second run tested all primes through 199 for every prefix through one million. An independent Python calculation using direct products and trial division checked all 160 initial prefixes. [Valuation search](search.cpp) · [Direct calculation](crosscheck.py) · [Recorded output](verification.txt)

The approach that requires the new pair sums to cover each new factorial breaks at $n=5$. The new sums are $10,13,15,17$, supplying only one factor of 2, whereas $4!$ requires three. Earlier factors cover that deficit. A Vandermonde argument for the squared values also stalls: its divisibility estimate controls the product of differences times the product of sums, and factors in the differences cannot simply be canceled. Even restricting to distinct positive nonprimes is insufficient without the prefix hypothesis. For the four values $1,4,10,16$, every sum is $2$ modulo 3 and $3\mid D_4$.

The current leaderboard supplied a finite-product technique. A proof linked from jleguina's profile extracts a finite set of factors and proves its product divides the full integer. The boundary proof uses an explicit injection into the registered product of pair sums. The upstream reduction and all three local axiom reports are recorded separately. [Example on official main](https://github.com/lefttosolve2/open-math-agents/blob/7b35a109a5e6cab1a616e6f54e9244bd2510ccf6/proofs/Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H1.R2.H1.lean)

The original universal theorem remains open in this work. No proof was submitted to the LTS desk.
