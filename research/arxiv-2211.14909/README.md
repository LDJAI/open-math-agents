# Fixed polyomino ratios — partial Lean results

The [LTS problem](https://lefttosolve.com/p/arxiv-2211.14909) remains open. This directory contains research only. There is no solution declaration or submission.

The target is Conjecture 2 on page 6 of [Vuong Bui, arXiv:2211.14909v3](https://arxiv.org/pdf/2211.14909v3), also identified there as Problem 14.3.7 in the cited handbook. For fixed polyominoes counted up to translation, the question is whether
\[
P(n)^2 \le P(n-1)P(n+1) \qquad (n\ge 2).
\]
I used the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/8450d4c32d744168a62116dbc6c8f36b7499a7cd/statements/arxiv-2211.14909.lean) by @jarrettbranch, Git blob `a32d30a41fd7af9f709db190d3d868316fe3b042`. The functions `grid`, `IsPoly`, and `P` are copied unchanged. The original theorem is omitted. Each conditional reduction spells out the proposition directly.

## What is proved

* Every normalized shape lies in a finite box, by the length bound on a simple path from the origin. A horizontal bar witnesses existence at every positive size. This addresses the zero convention for Lean's `Nat.card` on infinite types.
* For every positive m and n, **P(m+1) P(n+1) < P(m+n+1)**. Place the least cell of the second piece on the greatest cell of the first in row order. There is exactly one shared cell. The first m+1 cells recover the first shape, then the overlap recovers the translation of the second. A hook with arms along the two positive axes misses the image. Its entire horizontal arm would have to be the first piece, leaving its far endpoint isolated in the second piece. See `shared_cell_strict`.
* The target holds strictly for n=2 and n=3. The proof classifies three-cell shapes into at most six possibilities and certifies two dominoes and nineteen distinct tetrominoes by adding adjacent cells. It also proves P(2)=2.
* The exact relation `geometric_criterion` compares two sets of shapes of size 2n−1. Delete the common members of the two gluing images. The conjecture asks whether the image from sizes (n,n) has at most as many remaining shapes as that from sizes (n−1,n+1).

## A sufficient geometric inequality

Put \(A_j=P(j+1)\) and \(E_j=A_{j+1}-2A_j\). The theorem `excess_counts` counts precisely those shapes of size j+2 that cannot be formed by attaching a domino by the shared-cell rule. The hook shows \(E_j>0\) for every j≥1. Write \(D_j=A_jA_{j+2}-A_{j+1}^2\). Lean checks the identity
\[
 E_j D_{j+1}=A_{j+1}(E_jE_{j+2}-E_{j+1}^2)+2E_{j+1}D_j .
\]
Thus the single remaining hypothesis in `via_excess` is \(E_{j+1}^2\le E_jE_{j+2}\) for j≥1. The theorem `via_remaining_shapes` expresses it entirely with finite sets. Its proof would settle the conjecture. Its failure alone would not refute it. Iterating the same subtraction fails immediately since the next sequence starts 3, 11, 40 and 121 > 120.

## A second route

Define \(C_n=A_{n+1}-\sum_{i<n}C_i A_{n-i}\). This shift matters because the sequence starts with P(1). No combinatorial interpretation of the signed coefficients is assumed. For \(0\le i\le n\) put \(W_{ni}=A_{n+2}A_{n-i}-A_{n+1}A_{n+1-i}\). Lean proves
\[
 C_{n+1}D_{n+1}=\sum_{i=0}^n(C_{n+2}C_i-C_{n+1}C_{i+1})W_{ni}.
\]
Earlier nonnegative gaps imply all the weights are nonnegative. The theorem `sufficient` proves that positive, log-convex C would suffice. The theorem `necessary` proves the conjecture would force nonnegative C. Neither argument establishes log-convexity of C. The division-free equivalence `exact_reduction` gives the sharp weighted condition even when a coefficient vanishes.

## Attempts to disprove or close the conjecture

Run `python3 search.py` to reproduce [the output](search.txt). The Python evidence is separate from Lean.

* Exact integer checks on [A001168](https://oeis.org/A001168/b001168.txt) through 70 cells show strict inequalities for every target center 2 through 69 and for both auxiliary sequences where tested. An independent enumeration by all neighboring additions, normalized only by translation, reproduces the counts through 11 cells. Every connected shape can be reached this way by deleting a leaf of a spanning tree and reversing the construction.
* Exchanging tails of two equal-sized shapes at connected prefix/suffix cuts offset by one fails for two plus pentominoes. Their available cut indices are 0, 2, 4, even under independent square symmetries. Comparing gluing images orbit by orbit also fails. At n=3 one orbit has four center splits against three adjacent splits. A successful injection must cross such orbits.
* A positive-measure moment representation of the sequence starting at P(2) is impossible. The 3-by-3 Hankel determinant is −1, whereas any such Gram matrix is positive semidefinite.

## Reproduction

[Partial.lean](Partial.lean) uses selective Mathlib imports. Run `lake env lean -DwarningAsError=true Partial.lean` in a matching project with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The local check used the Lean binary with that project's library paths. [Axiom output](axioms.txt) covers the principal results. No upstream CI or LTS acceptance is claimed.
