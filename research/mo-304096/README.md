# A spatial Pascal theorem

**Problem.** Đào Thanh Oai asked in 2018 whether six successive plane sections involving two conics on a real quadric return to the starting point, and whether the three lines cut out by opposite pairs of joining planes are coplanar. The proof here establishes both claims for the ordinary construction with nonsingular conics, well-defined joins, distinct second intersections and distinct opposite planes. [Original question](https://mathoverflow.net/questions/304096) · [LTS listing](https://lefttosolve.com/p/mo-304096)

**Formalization and proof.** LDJAI. The statement and proof are in the top-level statements and proofs directories. The companion file Higher.lean proves a higher-dimensional extension of the hyperplane conclusion. The construction and its two conclusions come from the original author.

## Geometry and the choice of coordinates

Take real projective homogeneous coordinates $(x,y,u,v)$. Choose the first two basis vectors on the line common to the conic planes, and the last two at the given starting points $A_1,B_1$, one on each side of that line. This allows parallel affine section planes. The two sections have equations
$$q(x,y)+uL(x,y)=0,\quad v=0,\qquad q(x,y)+vM(x,y)=0,\quad u=0.$$
They have the same binary quadratic $q$ because they come from one ambient quadratic form. There is no square of $u$ or $v$ because the two starting vertices belong to the quadric. The mixed $uv$ coefficient is immaterial. Nonsingularity says each linear form is nonzero and $q$ is nonzero at its kernel direction. An invertible change in $(x,y)$ and rescaling of $v$ put the forms in the shape $y$ and $y-hx$, including $h=0$. Lean verifies this simultaneous normalization and the transport of both points and planes.

The formal hypotheses include $A_1\ne A_3$, $A_2\ne A_6$, distinct consecutive $B$ points and $P_1\ne P_4$. The six planes themselves are arbitrary inputs constrained by the usual unique plane through three given points. Equality of points and containment of lines are expressed by incidence. This describes the distinct-point hexagon in the source. A tangent counted twice would require a construction with intersection multiplicities.

## Why the chain closes

Write $q(x,y)=ax^2+bxy+cy^2$. In the finite chart, with $Q(t)=a+bt+ct^2$, the points on the two conics are
$$A(t)=[t,t^2,-Q(t),0],\qquad B(t)=[t-h,t(t-h),0,-Q(t)].$$
The starting parameters are $0,h$. For an odd-position parameter $s$ and an even-position parameter $t$, consider the plane with covector
$$P(s,t)=(a(s+t)+bst,\;-a+cst,\;st,\;s(t-h)).$$
It contains $A(s)$ and $A(t)$. Its value at $B(z)$ is
$$(z-t)\big(ah+(a+bh)s+(-a+chs)z\big).$$
The factor in parentheses defines exactly one projective root for each $s$ because the determinant of its coefficient map is $aQ(h)\ne0$. Denote that root by $R(s)$. Thus the two roots on the second conic are $t$ and $R(s)$. In the original order $0,x,v,y,w,z$ on the first conic, the second-conic order is consequently $R(0),x,R(v),y,R(w),z,R(0)$. Since $R(0)=h$, the sixth step gives $B_7=B_1$. The Lean proof uses homogeneous brackets and exhausts the point at infinity of each conic parametrization.

## Why the opposite lines share a plane

In the same finite chart the following are three expressions for one covector $H$:
$$
\begin{aligned}
H &= -(v-w)(y-z)P(0,x)+v(x-z)P(w,y)\\
  &= w(y-z)P(v,x)+v(x-y)P(w,z)\\
  &= w(x-z)P(v,y)+(v-w)(x-y)P(0,z).
\end{aligned}
$$
Each expression annihilates one opposite-plane intersection. The first and fourth planes differ, and $v(x-z)\ne0$, so $H$ is a genuine plane. Homogenizing every difference as a two-by-two determinant gives the identity for all projective parameters. This argument uses the bilinearity in the two parameters alone.

## A higher-dimensional extension

Let $E$ be any real vector space and let $A,B,C,D$ be four covectors on it. For homogeneous pairs $s,t$ put $P(s,t)=s_0t_0A+s_0t_1B+s_1t_0C+s_1t_1D$. Choose three row parameters $r,v,w$ and three column parameters $x,y,z$. In the six-position order $(r,x),(v,x),(v,y),(w,y),(w,z),(r,z)$, the intersections of opposite hyperplanes all lie in one hyperplane whenever $v,r$ and $x,z$ are respectively distinct as directions and the first hyperplane has a point outside the fourth. Higher.lean proves this for arbitrary $E$. For an ordinary arrangement one takes the six displayed covectors nonzero. This extends the incidence conclusion to higher dimensions. A chain of secant joins in an arbitrary higher-dimensional quadric would require specifying which hyperplanes to use.

## Verification and related work

The stock checker at upstream revision dbb8606181b078d7f080af126d4fb9195948786d accepted both files locally using Lean 4.33.1. The proof guard returned ok and OMA.solution depends only on propext, Classical.choice and Quot.sound. The statement file has the single placeholder required by LTS for translation review. The separate proof passes the audit against that statement.

Running exact_check.py with Python and SymPy reconstructs actual joins by determinant and finds the other root directly. With seed 304096, it checked closure and coplanarity in 240 nondegenerate rational constructions, including 89 with proportional linear forms and 153 with an infinite first-conic parameter. A sample can fall in both groups. The six computed line-basis points had rank at most three in every case.

Akopyan gave a related planar argument for a conic and a chain of circles. Horváth studied a planar closure construction with two starting circles and a concurrency theorem. I did not locate an earlier proof of the specific spatial statement during this search. [Akopyan’s answer](https://mathoverflow.net/a/235550) · [Horváth’s paper](https://dergipark.org.tr/en/download/article-file/1136687)
