# A288139

Partial research by LDJAI with OpenAI Codex, 12 December 2026 UTC.

Rémy Sigrist asked in [OEIS A288139](https://oeis.org/A288139) (17 June 2017) whether the sequence starting at 1 and always taking the least unused positive integer whose sum with the preceding term has at most four binary ones is a permutation. [Left to Solve](https://lefttosolve.com/p/oeis-a288139) uses Sudharsan Rajendiran's formal statement. The statement and reduction were read on lefttosolve2/open-math-agents main, statement blob 3f4aa085202ddffc4d483ae9c2718d3d93844856 at revision 6c868106179bd61705ef1bdeb23e9090e268a4a0.

The file imports [zangetsu787's reduction](https://github.com/lefttosolve2/open-math-agents/pull/129883). The head and injectivity lemmas adapt [xor2k's H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/180940). Related work by [caochengQwQ](https://github.com/lefttosolve2/open-math-agents/pull/181732) propagates omitted values to long intervals and gives multiplicative coverage. The argument here uses a binary state reset, then two forced predecessors and a quantitative count of residue classes.

## Result

Write H for the set of attained values. Either H contains every positive integer, or the proportion of classes modulo 2^k that meet H tends to zero. In the second case H even has zero upper Banach density. A lower bound on that proportion along any unbounded subsequence of depths would prove the conjecture. No such bound is established here.

## Proof

1. If x occurs and y is the smallest positive partner with an admissible sum, then y occurs. It was either used already or is forced next. Suppose B is a power of two, 0 < v < B, and p has three binary ones. From x = (2p+1)B+v this rule forces B−v. Every smaller positive addition leaves four ones in the prefix and at least one below it. Carrying to (2p+2)B gives at most four ones.

2. To show that an occurrence forces m, track the number of ones in the prefix above a suffix. A leading zero preserves the count. A leading one increments it, except that a fourth one reflects the remaining suffix v to B−v and resets the count to zero. Four consecutive ones thus guarantee a reset from any count from zero through three. In the reflected suffix the remaining leading ones become zeros. In particular if x forces m, then 16B−x with any prefix of weight at most three forces m. This is the lemma called block.

3. For 0 < m < B, apply the block twice. The result 240B+m and its reflection 16B−m inside width 256B both force m for every prefix of weight at most three. This paired property persists after prepending either bit, by the fourth-one rule. Hence for every t ≥ 0, an occurrence of t·256B+240B+m forces m. The reflected residue also works. A missing m therefore gives a missing class modulo D = 256B.

4. For 0 < y < B, either both 16B−y and 24B−y occur and y+1 occurs, or at least one of the two predecessors is absent. Indeed, if y+1 were missing it would be an unused legal partner of both predecessors. All additions strictly between 0 and y are impossible because 15 and 23 have four ones each. Both predecessors would have to be followed by y, contradicting injectivity. Using the reflected classes from step 3 at width 32B, it suffices to hit the two residues 496B+y and 488B+y modulo 8192B to force y+1.

5. Say a class y at depth k is full to depth l if every one of its 2^l refinements modulo 2^(k+l) meets H. Fullness to depth l+15 at y gives fullness to depth l at y+1 for 0 < y ≤ 2·2^k. For each 0 ≤ p < 2^l, apply step 4 with input y+p·2^k and width 2^(k+l+2). The two extra bits allow room at the endpoint. This actually forces y+p·2^k+1 itself.

6. Assume m is missing with D as above. For 2^k ≥ D and any 1 ≤ y ≤ 2^k, some y+d with 0 ≤ d ≤ D lies in the missing class modulo D. If y were full to depth L = 15D, truncate to 15d, then use step 5 d times. This would hit the class of y+d modulo 2^k, impossible since D divides 2^k. This is the uniform hole bound.

7. Counting the refinements. At every depth k with 2^k ≥ D each occupied class has at most 2^L−1 occupied descendants L levels later. An empty class has none. Hence after n such blocks the occupied fraction is at most (1−2^(−L))^n. The following limit argument is on paper. The fraction never increases between these depths. Each interval of length 2^k contains exactly one representative of each residue, giving the same bound there. Partition an arbitrary longer interval into such blocks and one shorter remainder. Taking first the interval length and then k to infinity gives zero upper Banach density.

The same count gives a power bound. Write α = log₂(2^L−1)/L < 1. For any interval of length N ≥ D, choose the smallest block depth n with D·2^(nL) ≥ N. The count is at most D·(2^L−1)^n ≤ D·(2^L−1)·(N/D)^α. Consequently, a bound on the maximum of the first N terms by N^(1+o(1)), even along a subsequence, would also suffice for the conjecture. The exponent loss here can be extremely small.

## Computation

Compile test.cpp with g++ -O3 -std=c++17 and run it with a local copy of [the OEIS table](https://oeis.org/A288139/b288139.txt) as the first argument. All 16,384 reference terms matched. The first two million terms include every number through 1,751,785. The largest term is 2,354,669. Recompiling with N set to 16777216 gives coverage through 14,216,866 and maximum 18,829,967. The search enumerates admissible sums in order and skips partners below the least unused value. Each chosen partner is checked for freshness. Exhausting the sum table terminates with an error. This finite test cannot establish a positive asymptotic density.

## Open step

A record crossing gives sparse sums, but the known multiplicative coverage bound allows zero density. To close this route one must exclude the sparse alternative for the actual greedy walk. A statement that the walk is unbounded or injective does not suffice.

## Verification

Lean 4.33.1, using the official statement and R1 reduction unmodified. Compile statements/oeis-a288139.lean as OMAStatements/S_oeis_a288139.lean and reductions/oeis-a288139.R1.lean as OMAReductions/R_oeis_a288139_R1.lean with matching output module paths on LEAN_PATH. Then run lean -j2 research/oeis-a288139/Result.lean. The statement's original placeholder remains in the imported module. All six printed axiom audits, including exactCriterion and sparse, returned only propext, Classical.choice and Quot.sound. The sparse theorem checks the explicit finite cardinality inequality in step 7. The passage to the limit and the power bound are paper deductions.

This is a research file. The full goal remains open, so there is no whole-solution checker verdict or submission.
