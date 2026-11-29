# The entire family with least entry two

Choose nonnegative integer roots for a triple with $a=2$.

$$
r^2=2b-1,\quad s^2=2c-1,\quad t^2=bc-1,\quad v^2=bc-b-c+2,\quad u^2=b+c-2.
$$

Set $X=2t$ and $Y=2v$. Then

$$
X^2=(r^2+1)s^2+r^2-3,\qquad Y^2=(r^2-1)s^2+5-r^2.
$$

The cubic theorem gives $c>64b^3$ for every irregular triple, so $s>4r^3$. The integer $r$ is odd. If $r=3$ then $b=5$ and the earlier square-coefficient theorem applies because $b-1=4$.

## An unconditional integer exclusion

The interval $4r^3\le s\le r^{19}$ is impossible when $r\ge5$. For integers $A,B,C$ define

$$
P(z)=(z^2-A^2X^2-B^2Y^2)^2-4A^2B^2X^2Y^2.
$$

Its four roots are the even signed sums of $AX,BY$. For even $C$, if $P(Cs-2)P(Cs+2)<0$, a root equals $Cs$. Two coefficient triples give two linear equations with sign choices. The certificates show that the two equations are incompatible with

$$
(r^2-5)X^2+(r^2-3)Y^2=2(r^4-4r^2-1)s^2.
$$

The eight modules A2Band1 through A2Band8 verify consecutive intervals with endpoints

$$
4r^3,\ 8r^5,\ 32r^5,\ 10r^9,\ r^{11},\ r^{13},\ r^{15},\ r^{17},\ r^{19}.
$$

On the first interval the triples are $(4r^2+1,4r^2-1,8r^3)$ and $(2r^2+1,1-2r^2,4r)$. In each interval the quartics in $s$ have Bernstein coefficients whose signs are certified for every $r\ge5$. The proof checks all four relative sign choices. This proves the original conclusion unconditionally in Lean whenever $a=2$ and $2c-1\le(2b-1)^{19}$.

## An upper bound from simultaneous approximation

For $r\ge7$ put $N=r^2$ and $q=rs$. Rationalizing the differences using the exact equations for $X,Y$ gives

$$
\max\left(\left|\sqrt{1-1/N}-Y/q\right|,\left|\sqrt{1+1/N}-X/q\right|\right)<2N/q^2.
$$

Fujita's Theorem 2.9 gives a lower bound $(181N)^{-1}q^{-1-\lambda}$, where

$$
\lambda=\frac{\log(12\sqrt{3}N+24)}{\log(27(N^2-1)/32)},\qquad N\ge26.
$$

Consequently $q^{1-\lambda}<362N^2$. For every integer $0\le d<100$ satisfying $(22N)^{100}5^d<(4N^2)^d$, one has $\lambda<d/100$ and $q^{100-d}<(362N^2)^{100}$. Taking $d=70$ gives $s\le r^{19}$ for $r\ge101$. For odd $7\le r\le99$, the module A2Result checks the exponents and ceilings by integer arithmetic. It gives $s\le r^{19}$ directly for $41\le r\le99$.

For $r=5$ one has $b=13$, $s^2=2u^2-23$, and $v^2=12u^2-143$. With $q=2u$, the respective errors of $2s/q,v/q$ as approximations to $\sqrt2,\sqrt3$ are below $286/q^2$. Rickert's lower bound $10^{-7}q^{-1.913}$ gives $q^{87}<(286\cdot10^7)^{1000}<10^{10005}$, so $s<10^{115}$. A2Rickert verifies all deductions from the stated literature estimates.

For odd $5\le r\le39$, A2Fixed checks 30 additional intervals in total, from $r^{19}$ to the respective ceilings. The signs hold over entire intervals by exact integer arithmetic. This exhausts every possible $r,s$. Regular triples produce the three required squares.

The earlier proof covers $a=5,10$. Every remaining $2\le a\le12$ except $2,5,10$ has a divisor in $\{3,4,7,11\}$ modulo which $-1$ is not a square. Thus the first square condition fails for those values. In A2Families the two published approximation theorems appear as explicit hypotheses. Their proofs are external.

## Literature inputs

- Y. Fujita, *The D(1)-extensions of D(−1)-triples {1, 2, c} and integer points on the attached elliptic curves*, Theorem 2.9, pp. 355–356. [Article](https://www.impan.pl/shop/en/publication/transaction/download/product/83774)
- J. H. Rickert, *Simultaneous rational approximations and related diophantine equations*, Math. Proc. Cambridge Philos. Soc. 113 (1993), 461–472. [Article](https://doi.org/10.1017/S0305004100076118)
- M. A. Bennett, *Simultaneous Approximation to Pairs of Algebraic Numbers*, equation (1.3), quoting Rickert. [Article](https://personal.math.ubc.ca/~bennett/paper5.pdf)
