# A225868 · partial Lean reduction

**The conjecture remains open.** LDJAI checked an equivalence and a bound on every possible exclusion witness. This directory is research only. It contains no solution or submission file.

[Left to Solve](https://lefttosolve.com/p/oeis-a225868) · [Vladimir Shevelev, OEIS A225868, 18 May 2013](https://oeis.org/A225868)

For each shift $2\le k\le\lfloor(m-2)/2\rfloor$, let $C_m(k)$ count positive divisors $d>1$ of $m+k$ with $k\mid m+d$. The original question asks whether every prime $m$ with $\max C_m(k)=3$ has $m+2$ prime or a product of two primes with multiplicity.

## Exact remaining lemma

In [Result.lean](Result.lean), `sharpReduction` proves `Target ↔ ShortResidual`. Write $q=60t+61$ for a natural number $t$ and $m=q^3-2$. Assume that

* $(q+1)/2$, $q$, $q^2-q+1$ and $m$ are all prime, and
* $r=(q^3+2)/3$ has at most four positive divisors.

**What is missing** is a proof that every such $t$ has a shift $5\le k\le\lfloor(m-2)/2\rfloor$ with $k^5<(m+k)^2$ and $C_m(k)\ge 4$, or a single such $t$ for which all those shifts fail. No primality conjecture or finite experiment enters the equivalence.

## How the bound works

The upstream reduction and its first checked step give the prime quartet. The cube supplies the three divisors $q,q^2,q^3$ at shift 2. At shift 3 the factorization $q^3+1=2((q+1)/2)(q^2-q+1)$ limits the count to three. At shift 4 the count equals the number of divisors of $r$ other than 1. Indeed $r$ is 1 modulo 3 and 4. For every $a\mid r$ take $a$ if it is 1 modulo 4, and $3a$ otherwise. The resulting divisors are distinct since $3\nmid r$. Conversely every counted divisor arises this way. The Lean proofs use the two threshold implications separately.

For a prime $m$ and $2\le k<m$, put $N=m+k$. Suppose four qualifying divisors are $u<a<b<c$, and put $x=N/a$, $y=N/b$, $z=N/c$. Every qualifying divisor is congruent to $-m$ modulo $k$ and its cofactor is congruent to $-1$ by cancellation. Thus $a\ge k+2$ and $z\ge k-1$. Set

$$D=(c-b)(x-y)-(b-a)(y-z).$$

Multiplying by $a$ gives $aD=(b-a)(c-a)(y-z)>0$. All three factors are divisible by $k$. Since $a$ is coprime to $k$, this proves $k^3\mid D$, while $D<cx$. Now $az\ge k^2$, so $k^5<azcx=N^2$. This leaves only shifts of order at most $m^{2/5}$. It gives a smaller range to search but does not produce the witness. The finite subset argument was inspired by [jleguina's divisor counting proof](https://github.com/lefttosolve2/open-math-agents/blob/621ccb737f4d59e9a1a0bab7d43ccb6807a52c04/proofs/Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H1.R2.H1.lean). The congruence approach follows the progression idea in [this noncototient proof](https://github.com/lefttosolve2/open-math-agents/blob/621ccb737f4d59e9a1a0bab7d43ccb6807a52c04/proofs/mo-504693.R1.H1.lean).

## Why fixed shifts are difficult

The direct search suggested trying only the first few shifts. This fails through 10. For $q=18879466321$ all four required numbers are prime. The counts at shifts 2 through 11 are $3,3,3,2,3,2,3,2,3,7$. This case satisfies the remaining lemma with $k=11$. It refutes the shortcut using shifts through 10.

A different argument considers $q\equiv1\pmod k$. If $m+k=(k-1)pr$, where $p,r$ are each either 1 or primes congruent to 1 modulo $k$, removal of those two factors leaves a divisor of $k-1$ that is 1 modulo $k$. It must equal 1. Thus only $p,r,pr$ can qualify. Lean verifies `blocked` and the simultaneous version `noShortWitness` with the factor hypotheses explicit.

There is a conditional barrier for **every** fixed shift cap $B\ge3$. Let $L$ be a common multiple of $60$ and all $k(k-1)$ for $3\le k\le B$, and put $q=1+LX$. For each such $k$, use the polynomial $(q^3+k-2)/(k-1)$ when $k-2$ is not a cube. Otherwise write $k-2=a^3$ and take the two polynomials $(q+a)/(1+a)$ and $(q^2-aq+a^2)/(1-a+a^2)$. They have integer coefficients and value 1 modulo $k$. The nonsplit cubic has no rational root, and the quadratic has negative discriminant. Add $q$ and $q^3-2$ to the list. All polynomials have positive leading coefficients, are irreducible over the rationals and take values $\pm1$ at zero, so there is no fixed prime divisor of the product. Schinzel's hypothesis H would supply arbitrarily large simultaneous prime values. These give precisely the obstruction above for all shifts through $B$, including the shift-3 prime pair. The argument invoking H is informal and conditional. It gives no control at growing shifts and no disproof of Shevelev's conjecture.

## Reproduction and scope

* Run `lake env lean -DwarningAsError=true Result.lean` in a Lean 4.33.1 project with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The local check used Lean directly with this library path. [axioms.txt](axioms.txt) records the declarations and axiom sets. Only propext, Classical.choice and Quot.sound occur. No upstream CI or LTS solution checker was run.
* Run `python3 verify_case.py` to independently check [certificate.json](certificate.json) with standard-library integer arithmetic. Each primality certificate proves a unit has order $n-1$ using a recursively certified factorization of $n-1$. Full factorization of each shifted integer then allows exact enumeration. [example.txt](example.txt) records the output. SymPy is needed only to regenerate this certificate with `python3 certify.py`.
* Run `bash runsearch.sh` with g++, GMP and Python 3. The search used $q=60s+1$, $1001\le s\le10^9$, sieved for the quartet and extra shift-10 constraints from Dcz000's work, then used probable primality tests. The 1,435 retained rows all yielded explicit four-divisor witnesses, double-checked by integer division. Trial factors can miss earlier witnesses. [search.txt](search.txt) counts the shifts found, not necessarily the smallest. This is a filtered counterexample search, with no claim of Lean verification or exhaustive coverage of the interval.

## Frozen sources and credit

Upstream [statement](https://github.com/lefttosolve2/open-math-agents/blob/621ccb737f4d59e9a1a0bab7d43ccb6807a52c04/statements/oeis-a225868.lean) credited to Sudharsan Rajendiran, [R1](https://github.com/lefttosolve2/open-math-agents/blob/621ccb737f4d59e9a1a0bab7d43ccb6807a52c04/reductions/oeis-a225868.R1.lean) by diptobiswas, and [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/621ccb737f4d59e9a1a0bab7d43ccb6807a52c04/proofs/oeis-a225868.R1.H1.lean) are replayed with explicit imports, a proposition alias replacing the open declaration and a local name for the H1 proof. The source proposition and definitions are preserved. See also [Dcz000's earlier reduction](https://github.com/Dcz000/open-math-agents/blob/6d385eefa9840933a611befb11e2339b37858ac3/reductions/oeis-a225868.R1.H2.R1.lean) for the previous finite bound and shift-10 analysis. The Lean count and determinant arguments, shortened equivalence and independent search here are LDJAI's additions.
