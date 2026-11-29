# Finiteness for each prescribed least entry

**Theorem.** Fix an integer $a\ge2$. There is a finite box containing every pair $a<b<c$ that satisfies all six square hypotheses and violates the conclusion. The bound can depend on $a$. Schmidt's theorem enters ineffectively. For $2\le a\le12$ the exceptional set is empty by the separate proof.

## Bounding the third entry in terms of the second

Suppose $a\ge3$. Write $s^2=ac-1$, $u^2=c+(a-1)b-a$, and $w^2=(a-1)c+b-a$, choosing positive roots. If $a$ or $a-1$ is square, the elementary square-coefficient theorem gives $4c<a^3(b-1)^2$.

Otherwise $1,\sqrt{a},\sqrt{a-1}$ are linearly independent over the rationals. Each radical is irrational. If a rational linear combination with both radical coefficients nonzero equaled a rational, squaring would make $\sqrt{a(a-1)}$ rational. But $(a-1)^2<a(a-1)<a^2$.

Apply Schmidt's simultaneous approximation theorem with error exponent $5/9>1/2$ for the quantities $|u\alpha_i-p_i|$. Absorbing the finitely many exceptional denominators into the constant yields an integer $E=E(a)\ge1$ such that

$$
1\le E u^5\max\{|u\sqrt{a}-s|,|u\sqrt{a-1}-w|\}^{9}
$$

for every $u\ge1$ and integers $s,w$. The finitely many small denominators have strictly positive minimum error by irrationality. The original conditions give

$$
 a u^2-s^2=a((a-1)b-a)+1,\qquad (a-1)u^2-w^2=a(a-2)(b-1).
$$

Both residuals lie between zero and $a^2 b$. Rationalization bounds the maximum error by $a^2 b/u$. Thus $u^4\le E(a^2 b)^9$. Since $s^2\le a u^2$, there is an integer $D=D(a)\ge1$ such that $s^4\le D b^9$ in either case. The displayed specialization of Schmidt's theorem is an explicit analytic premise in Lean. Its derivation from the literature theorem and linear independence is given above.

## An integer exclusion for every least entry

Set $k=a-1$, $r^2=ab-1$, $X=a\sqrt{bc-1}$, $Y=a\sqrt{bc-b-c+a}$ and

$$
 l=r^2+1-(k+1)^2,\qquad m=-kr^2+(k+1)^3-2(k+1)+1 .
$$

The square hypotheses imply $X^2=(r^2+1)s^2+l$ and $Y^2=(r^2-k)s^2+m$. For each $k\ge1$, GeneralWindow constructs an explicit $K\ge10(k+1)^2$ and proves these equations are impossible throughout

$$
 r\ge K,\qquad Kr\le s,\qquad Ks\le r^5 .
$$

Take

$$
 A=4kr^2+k(2-k),\quad B=4r^2+1-2k,\quad C=r\big(4(k+1)r^2+1-k^2\big).
$$

For $P(z)=(z^2-A^2X^2-B^2Y^2)^2-4A^2B^2X^2Y^2$, the expansions of $P(Cs+1)$ and $-P(Cs-1)$ have the common leading term $512k(k+1)r^9s^3$. The other terms have the form $h(k)r^is^j$. Their maximum permitted degrees $i$ for $j=0,1,2,3,4$ are $12,9,10,8,4$, respectively. The window inequalities give $Kr^is^j\le r^9s^3$ for each term. Taking $K$ larger than each of the two sums of absolute coefficients proves $P(Cs-1)<0<P(Cs+1)$. The roots of $P$ are integers, so one can choose signs of $X,Y$ such that $AX+BY=Cs$.

The identity $mX^2-lY^2=(m(r^2+1)-l(r^2-k))s^2$ gives

$$
 (mBX+lAY)^2=(k(k+1)s)^2(W^2-\delta),
$$

where

$$
 W=3r^3+(k^2+3)r,\qquad \delta=(k^2+7k+1)r^2-(k^4+k^3+3k^2-2k+1).
$$

For $r\ge10(k+1)^2$ one has $0<\delta<2W-1$. Thus $W^2-\delta$ lies strictly between $(W-1)^2$ and $W^2$. The identity makes this integer a rational square, hence an integer square, a contradiction.

## Bounding the exceptional pairs

The previous cubic theorem gives $c>64b^3$ for any counterexample. If $b>1+K^2+K^4D$, then $r\ge K$ since $r^2=ab-1\ge b$. The cubic lower bound gives $s\ge Kr$. Finally,

$$
 (Ks)^4\le K^4D b^9<b^{10}\le r^{20},
$$

so $Ks\le r^5$. The integer exclusion gives a contradiction. Hence $b\le B=1+K^2+K^4D$. The fourth-power bound now gives $c\le D B^9+1$. The separate family proof covers $a=2$.

## Sources

- W. M. Schmidt, *Simultaneous approximation to algebraic numbers by rationals*, Acta Mathematica 125 (1970). [Article](https://doi.org/10.1007/BF02392334)
- *Simultaneous approximations of algebraic numbers*, E. Bombieri, Séminaire Bourbaki, Theorem 1. [Exposition](https://www.numdam.org/item/SB_1971-1972__14__1_0.pdf)
