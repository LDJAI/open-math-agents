# A quasi-disjoint family cannot have the size of the power set

LDJAI, December 2026. Proposed solution to [Dominic van der Zypen's question, 3 March 2015](https://mathoverflow.net/questions/198950). The question asks for consistency with ZF, without the axiom of choice.

**Theorem (ZF).** If X has at least six elements, there is no injection
\(f:\mathcal P(X)\longrightarrow\mathcal P(X)\) with
\(|f(A)\cap f(B)|\leq 1\) whenever \(A\ne B\).
In particular, the answer to the original question is **no**. A bijection onto the proposed family followed by inclusion would give such an injection.

## A uniform diagonal on well-ordered sets

Let T be a *given well-ordered* set with at least six elements. Write
\(C(T)=(T\sqcup\{*\})^2\), using a fresh symbol. For any table
\(R:C(T)\to\mathcal P(T)\) we can specify, uniformly in T, its order and R, a subset D different from every row.

* If T has finite size n, then \((n+1)^2<2^n\). This starts at 49 < 64 and the left side grows by a factor less than two thereafter. Take the first missing binary word in the given coordinate order.
* Otherwise fix the unique increasing bijection of T onto its ordinal type α. In Gödel's constructible universe L, α is still an infinite ordinal. L satisfies choice and has a definable canonical well-order. Take its first injection from \((\alpha\sqcup\{*\})^2\) into α. The finite tuples of ordinals in this domain are the same in L and V, so this particular map is still an injection in V, even if α has changed cardinality. Transport it along the increasing bijection to get j from C(T) into T. Put
\[
 D=\{j(c):c\in C(T),\ j(c)\notin R(c)\}.
\]
At j(c) this disagrees with row c.

This uses the constructible universe theorem **in ZF**. Neither T nor the table has to belong to L. The only data requested of L are maps between ordinals and finite tuples of ordinals. Their selection is by a single defining formula, so Replacement applies. Merely observing for each T that some row is missing would leave a choice problem at the recursion step.

## The construction

Suppose f exists. Fix six distinct points once. Put \(\kappa=h(\mathcal P(X))\), the Hartogs ordinal of the power set. We will recursively produce distinct subsets \(A_i\) of X for every \(i<\kappa\).

At stage i write \(B_j=f(A_j)\) for \(j<i\). Prepend to this indexed list the six singleton sets of the fixed points. Every two different positions have intersection of size at most one, even if a singleton occurs twice.

Assign each point x its tag τ(x), the first two list positions containing x, padded on the right with stars if necessary. The occupied tags T are well ordered lexicographically by the position order with a star adjoined. The six marked points have distinct first coordinates. Two points of the same tag have identical membership in every listed set. Indeed, if the tag has two actual positions the points coincide by the intersection condition. Otherwise the tag is the entire membership list.

For each j below i let \(S_j=\tau[B_j]\subseteq T\). Then \(B_j=\tau^{-1}[S_j]\). These supports are distinct, and two different supports have at most one common tag, since any two common tags would supply two different common points. No set of representatives is needed. Encode each support by its first two tags, padded as before. The codes \(c_j\in C(T)\) are distinct by the same two-position argument, including for empty and singleton supports.

Define the row of code \(c_j\) to be
\[
 R(c_j)=\{t\in T:\forall x\in X,\ \tau(x)=t\Rightarrow x\in A_j\}.
\]
Use the empty row at unused codes. Take D from the uniform diagonal and set \(A_i=\tau^{-1}[D]\). If this equals any previous \(A_j\), its row is precisely D since each tag is occupied. This contradicts the diagonal. In particular we never assumed the earlier inputs were unions of the current tag classes.

All steps define unique outputs from the history. Ordinary transfinite recursion in ZF now gives an injection of κ into the power set of X, contrary to Hartogs' theorem. This proves the theorem.

## Checks and a second way to obtain the pairing

One can avoid L. Here are details since the uniformity issue is important. Recursively on infinite ordinals α, construct an injection of the square of α into α. At a successor β+1 shift the finite ordinals by one, send β to zero and fix the remaining elements below β. Compose the resulting injection into β on both coordinates with the previously constructed pairing on β.

At a limit α order its square by maximum coordinate and then lexicographically. If its order type is at most α, use ranks. Otherwise the element at rank α has maximum coordinate γ below α. The first α pairs therefore lie in the square of β = γ+1 < α, and β is infinite. Enumerating these pairs and then applying the earlier pairing on β gives an injection of α into β. Use this injection on both coordinates and pair again in β. This recursion is deterministic. A shift on the finite ordinals absorbs the extra star. This gives the same diagonal argument with only elementary ordinal theory.

A different attempted argument would map pairs of points onto the blocks and invoke Cantor. That does not work in ZF. Peng, Shen and Wu, [A surjection from square onto power](https://arxiv.org/abs/2207.13300), establish consistency even for a surjection from unordered pairs onto a power set. The distinction here is the sparse incidence relation, which allows compression **on the well-ordered history**.

For a finite independent test, the maximum size of a family on n points is exactly \(1+n+\binom n2\). Each set of size at least two consumes at least one pair that no other set can use. Taking all sets of size at most two attains the bound. The included dynamic program checks all compatible pair-resource patterns through n = 5. In particular the assertion fails at two points and holds already at three. The six markers simplify the padding count.
