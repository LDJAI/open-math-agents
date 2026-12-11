# A291712 · Cofinite columns

**Partial Lean result, 11 December 2026.** [Rémy Sigrist's conjecture](https://oeis.org/A291712) asks whether every ordered pair of positive integers occurs exactly once. [LTS target](https://lefttosolve.com/p/oeis-a291712). Research by LDJAI with OpenAI Codex. Sudharsan Rajendiran formalized the statement. Air-crypto's [reduction](https://github.com/lefttosolve2/open-math-agents/blob/05859ddb9d4a39347d3db9f19f471b2c19838276/reductions/oeis-a291712.R1.lean), following CubeJerry and i-kacba, supplies recurrence, loops, uniqueness and at least one orientation of every unordered pair. The Lean file reproduces that prefix with attribution. The new section begins at edge. The use of a two-state parity update was inspired by [jleguina's finite-state work](https://github.com/lefttosolve2/open-math-agents/pull/87963).

## A bound for each destination

Fix y ≥ 1. Take any finite set S of values above y that never lead to y. Suppose u,v in S appear consecutively. At u, the unused choice y lost to a larger v. Thus its most recent occurrence had the parity of the position occupied by v. Since v differs from y, this parity is unchanged and y becomes admissible immediately after v. Greediness and the absence of v → y force the next value w below y.

Map every observed internal edge (u,v) to (v,w). This map is injective because consecutive pairs never repeat. For n members there are at most n(y−1) internal edges. Counting loops and at least one orientation per distinct pair gives at least n(n+1)/2. Hence n = 0 or n ≤ 2y−3. The same bound holds for the entire exceptional set above y by taking finite subsets. For each y, all sufficiently large x therefore lead to y exactly once. For y = 1 this covers every x, using the loop at 1.

## A second route

For x ≠ y, find y disjoint intervals with x at both ends at opposite parities and no y inside. If x → y is missing, at least one endpoint in each interval must lead below y. Indeed, the parity of the most recent y cannot block both choices. Those y departures must have distinct positive successors below y, impossible. The theorem sufficient returns the exact registered type under this window hypothesis. It remains unproved for arbitrary x and y. Even one exceptional x above y = 2 is consistent with the counting bound. Such an x would have to exhibit x,x,1 because of its loop.

## Verification

Use Lean 4.33.1 and the formal-conjectures environment at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In that environment make the official statement available as OMAStatements/S_oeis_a291712.lean from upstream 05859ddb9d4a39347d3db9f19f471b2c19838276, statements/oeis-a291712.lean (Git blob f27fe47744f8342ac59d6d87e3a4381e5b4a82d7). Put the research file in the working directory and run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o OMAStatements/S_oeis_a291712.olean OMAStatements/S_oeis_a291712.lean
lean A291712.lean
python3 experiment.py
```

The unchanged statement contains the platform placeholder. All six printed axiom checks on the partial results returned only propext, Classical.choice and Quot.sound. The research file SHA-256 is 04c0089ee8b560c6782796399d8eb571a553c0a720036e0c5640ad7073ccbc7c. No unconditional solution or official submission checker verdict.

The first 150,000 terms reproduced all 84 displayed OEIS terms and gave 149,999 distinct pairs. Every pair in the 200 by 200 square had appeared by pair start 75,764. The 300 by 300 square still lacked 1,271 pairs at the cutoff. Consecutive-return intervals supplied disjoint window certificates for all 1,521 off-diagonal cases with x,y ≤ 40 and y ≥ 2. These finite observations do not settle eventual coverage.
