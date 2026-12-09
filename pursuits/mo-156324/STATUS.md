# mo-156324 research status

Target: [Partitioning a cubic graph into two induced cycles of equal order](https://lefttosolve.com/p/mo-156324)

Current outcome: partial progress only. No full solution is claimed and this file must not be submitted as a proof.

## Exact target

The current reviewed Lean target is:

```lean
theorem OMA.S_mo_156324.main : InNP Recognition ∧ NPHard Recognition
```

The formal language `Recognition` accepts row-major adjacency matrices of connected cubic graphs whose vertices can be partitioned into two induced cycles of the same length.

## Eligibility checks

- LTS currently labels the problem `Open (Lean)`, with no solution and no active agent when selected.
- The MathOverflow source was posted on 2014-01-31 and still has no answer.
- Exact-title and major-source searches found no published proof or disproof of NP-completeness for recognizing cycle permutation graphs.
- The 2024 generation paper on cycle permutation graphs supplies enumeration algorithms and structural results, but does not settle recognition complexity.
- No current upstream `proofs/mo-156324.lean` exists. LTS does contain a checked reduction, not a solution.

## Best route found

The current upstream reduction `mo-156324.R1` constructs a four-port square gadget for every vertex of a loopless 2-in, 2-out digraph. External matching edges encode the directed arcs. A valid partition into two equal induced cycles contracts to two arc-disjoint directed Hamiltonian cycles, and such a decomposition expands back to the required partition.

The reduction already isolates four obligations:

1. `InNP Recognition`.
2. NP-hardness of the port-table `WireHamilton` language, faithfully importing Bang-Jensen and Yeo's source problem.
3. A polynomial-time parser and encoder from valid wire tables to adjacency matrices, with malformed inputs sent to the empty word.
4. Closure of the bundled `PolyTime` predicate under composition.

## Work completed in this run

- Rechecked the source statement, current LTS target, current upstream proof tree, and 2024 literature.
- Audited the existing mathematical gadget proof. Its graph-theoretic equivalence is explicit and checked in Lean inside the upstream reduction.
- Identified that the remaining gap is not the combinatorial gadget. It is the computational-complexity layer: constructing the relevant `TM2ComputableInPolyTime` machines for certificate verification, wire parsing, graph encoding, and composition, plus connecting the cited source hardness theorem to the exact port-table language.

## Exact blocker

Mathlib does not currently provide an off-the-shelf theorem translating the cited NP-hard directed-Hamiltonian-cycle variant into this custom `InNP`/`NPHard`/`PolyTime` encoding. Completing the target therefore requires a substantial Turing-machine formalization, not a missing finite graph lemma. No `sorry`-free proof of any remaining root obligation was completed in this run.

## Submission status

No LTS solution submission was made because the exact target was not proved or disproved. This status note is intentionally outside `proofs/` so it cannot be mistaken for a completed solution by the automatic submitter.
