# Three-prime reduction for the cubic residue count conjecture

Let C(n) count the image of cubing in Z/nZ. The target is the classification of positive n with 3C(n)=n+2. Call a prime p split if p is 1 modulo 3, and a prime q inert if it is 2 modulo 3. Below, q<r are distinct inert odd primes. The exact registered definition of C is used throughout the Lean proofs.

## The five remaining exponent pairs

For n=p q^a r^b with p split, q>1344 and a,b at least two, Lean proves that a solution requires

    (a,b) ∈ {(2,2), (3,3), (3,5), (5,3), (5,5)}.

All three prime sizes are unrestricted above the specified threshold. Separately, the exact integer search excluded every such three-prime modulus with q≤100000, with both exponents unrestricted. Earlier results exclude the all-inert three-prime case and force every composite solution with three prime factors to have the displayed form. The five exponent pairs and moduli with more prime factors remain open. No full solution was submitted.

### Derivation

Write X=q^a, Y=r^b, P=p+2, D=q²+q+1 and E=r²+r+1. For an inert prime q,

    D C(q^a) = q²X+c,
    c = q+1, q²+q, q²+1 according as a is 0, 1, 2 modulo 3.

The proof uses the initial values at exponents 0, 1 and 2 and the local cube-count recurrence at step 3. Define d analogously for r. CRT turns the equation into

    (U−V)XY + LX + MY + H = 0,
    U=Pq²r², V=pDE, L=Pq²d, M=Pr²c, H=Pcd−2DE.

An inert prime cannot divide any number s²+s+1. Otherwise s would be a cube root of unity modulo that prime. Its multiplicative group has order coprime to 3, so s would be 1 and the prime would divide 3. In particular U−V is nonzero modulo both q and r.

Set k=U−V. Factoring gives (kX+M)(kY+L)=LM−kH. The two factors are nonzero modulo r and q respectively. The previous projection theorem gives p+3≤2q. The last-prime density interval gives r<2q². With Z=q³r², the coefficients satisfy |k|,|H|≤8Z and L,M≤4Z. Each factor has absolute value at most 80Z², giving X,Y≤84Z². For q>1344 this gives a≤14 and b≤10. A separate comparison with the nonzero integer |k| shows a<8 or b<6. Neither exponent is 1 modulo 3, and reducing the original equality modulo 3 shows that a+b is even. These constraints leave 19 pairs.

Applying each local count equation with the other prime power in the fixed cofactor gives a≤2b+3 and b≤a+3. This leaves 11 pairs. The terms in the bilinear equation then exclude (6,6), (6,8), (9,3), (9,5) and (11,5). The bounds and the candidate sets are checked with exact natural-number and integer arithmetic in Lean.

The final exclusion is (6,2). The one-prime bound forces q²≤2r. With the last-prime density inequality and p+3≤2q, this gives p+3=2q. Put J=2q²−7q+20 and G(r)=(q+3)r²−(2q−1)q²r+(2q−1)q². The exact local formulas imply −16≤G(r)<0. But J and r are odd, so r≥J or r≤J−2. On the relevant range q²≤2r the quadratic comparison gives G(r)≥G(J)>0 in the first case and G(r)≤G(J−2)<−16 in the second. This rules out the last extraneous pair.

## The inert primes in a surviving triple must be far apart

For each of the five remaining exponent pairs, a solution with q>1344 also requires (r−q)²>2q. Write r=q+2d. Since the two odd primes have the same residue modulo 6, d≥3. If the spacing condition fails, write d=u+3 and q=2d²+t with u,t nonnegative integers.

For e=2,3,5 let L_e(s) be the local cube-count polynomial. The respective polynomials are s²−s+1, s³−s²+1 and s⁵−s⁴+s²−s+1. Regard the equation as an affine function of the proposed split prime z,

    F(z)=(z+2)L_a(q)L_b(r)−z q^a r^b−2.

For (2,2) put k=q+d−1. For the other four pairs put k=q+d−2. Substitution gives strictly positive F(k) and −F(k+1) in all five cases. Each reduces to a polynomial in u,t with nonnegative coefficients and positive constant term. An affine function with these signs has its unique zero strictly between two consecutive integers. It therefore cannot vanish at the split prime p.

## Exact search with unbounded exponents

For each inert q≤100000, the split prime must satisfy q−2<p≤2q−3. For the lower bound use C(q^a)≥q^(a−1)(q−1)+1 and the analogous estimate at r. If q≥p+2 then (p+2)(q−1)(r−1)≥pqr, and the added local terms make the count strictly too large.

For a fixed pair p,q, let A=P C(q^a) and B=pX. From A C(r^b)=B r^b+2, the final-prime theorem gives r<A/(A−B)<r+2 at b=2 and r<A/(A−B)<r+1 at b≥3. In the search the exponent being tested first is a, and the second exponent b is initially unknown. One must therefore consider both adjacent candidates for r unless the second is excluded by parity or a separate bound. See the audit of this point in VERIFICATION.md.

If K=Pq²−pD, which is positive, the limit of A/(A−B) from below is Pq²/K. Its distance from the limit is P c pD / (K(KX+Pc)). Once KX>P pD(q²+q), the floor is ceil(Pq²/K)−1 for every later exponent. For each admissible prime r, the bilinear factorization bounds the possible X for the entire remaining tail. The code checks the original equation on every reported solution. The odd primes r and the exponents a,b have no imposed search cutoff. A second implementation used the separately proved absolute exponent bounds and a direct sum of unit counts at each prime power. It reproduced the result on the same 9,973,225 prime pairs.

## A finiteness consequence for bounded numbers of prime factors

Here is a written corollary of the local formulas and the formally checked limiting-density obstruction. The subsequence argument in this section is given as an ordinary mathematical proof.

Fix integers k and B. There are at most finitely many positive composite solutions with at most k distinct prime divisors and least prime divisor at most B. For solutions having only inert prime divisors, the conclusion holds without a bound on the least divisor.

Suppose that there is an infinite sequence of distinct such solutions tending to infinity. Pass to a subsequence with a fixed number of prime factors and a fixed choice of whether a split prime occurs. In the mixed case the split prime is bounded. Indeed if the least prime is split then p≤B. If the least prime q is inert then q² divides n and p+3≤2q≤2B. The split prime occurs only once, so we can fix it on a further infinite subsequence. In the all-inert case there is no split prime to fix.

Order the inert primes in each factorization. Each of the finitely many prime coordinates can in turn be held constant on an infinite subsequence or made to tend to infinity. For the constant prime coordinates do the same with their exponents. Group all fixed prime powers with fixed exponents into m, including the split prime if present. Let S be the set of constant primes whose exponents tend to infinity. Every prime in S is inert and coprime to m. Also 3 does not divide m because it does not divide any solution.

A prime tending to infinity contributes limiting density 1, uniformly in its exponent, by the upper bound 1 and the lower bound 1−1/q from the unit cubes. A constant inert prime q with diverging exponents contributes limiting density q²/(q²+q+1). By CRT and 3C(n)/n=1+2/n, the limit therefore requires

    3 C(m) ∏_{q∈S} q² = m ∏_{q∈S} (q²+q+1).

If S is empty this contradicts 3∤m. Otherwise take q∈S. This prime divides the left side and is coprime to every factor on the right side, by the cyclotomic nondivisibility lemma. This is a contradiction. The argument supplies no uniform bound on the number of prime factors, and it permits an unbounded least prime in mixed families.
