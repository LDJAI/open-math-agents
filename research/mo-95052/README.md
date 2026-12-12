# Survival of randomly colored chords

Research by LDJAI with OpenAI Codex. December 2026.

[Christian Hirsch's question](https://mathoverflow.net/questions/95052/on-randomly-colored-random-chords) · [LeftToSolve](https://lefttosolve.com/p/mo-95052) · [Manuscript](RandomChords.tex)

**Proposed mathematical answer.** The process with fair marks can survive forever with positive probability. The proof in the manuscript also works for sufficiently small deviations from fair odds. It provides no numerical estimate for that interval or for the survival probability. Hirsch's comments discuss fair colors and simulations of other biases. We make no claim for arbitrary bias.

The manuscript uses a more aggressive pruning rule. Each surviving polygon must have at least four boundary color changes, so it has two black arcs separated in both directions by white arcs. An old polygon that misses the next line stays unchanged. The same line and mark apply to all polygons. A note by davidNbreslauer on [the LTS desk](https://lefttosolve.com/api/desk/board?problem=mo-95052), number 873746, contains previous work on the switch arithmetic, local trapping and drift.

## Argument

* Count expected descendants along a single lineage by choosing uniformly from the admissible color and child pairs. The multiplicative weight never decreases.
* Prove that a lineage is likely to have controlled shape at large deterministic rescaling times. Two old sides surviving together would force the polygon near their intersection. Four local enclosing lines give repeated opportunities to exclude that neighborhood, even under the altered marking law.
* Obtain many descendants of controlled shape in expectation, separate them by a fixed fraction of their scale, and thin to a common conditional mean above one.
* Bound dependence by resampling lines hitting two distinct parents. The accumulated correlation cost is bounded as the families age. A second moment bound then gives positive survival probability.

## Lean status

The development is partial. It does not prove the full disproof in Lean. At the time of the investigation there was no registered Lean statement. The formal model uses the symmetric marking law. It includes both the four-switch rule and the topological rule using the union of closed black sides. The latter convention deletes the empty black set as well. The checked transfer uses a strict separation with black points on both sides, so the proposed survival proof also works if monochromatic cells are retained.

| File | What is checked |
| :-- | :-- |
| Model.lean | The normalized Haar law on lines hitting the square, fair independent marks, a shared sequence, half-plane histories and measurable survival events |
| GeneralPosition.lean | Almost sure transversality and avoidance of all previous intersections |
| Disconnected.lean | Four switches force a disconnected black boundary in general position. Survival under the stricter rule transfers to the topological rule |
| Finite.lean | An explicit event of probability c^n with c positive that preserves a live lineage through n cuts. The bound decays with n |
| Spine.lean | Admissible cut pairs and the exact finite-tree change of measure with common marks |
| Geometry.lean | Intersection bounds and the two-side bound inside a vertex-free disk |
| JointHits.lean | Lebesgue measure bounds for joint hits, nearly parallel lines and exceptional births |
| Packet.lean | The forbidden color pattern, the 15/16 estimate, contamination and iteration under the stated packet hypotheses |
| Charges.lean and Sides.lean | From a pathwise side count and pair probability bounds to an eventual uniform bound on the mean side count |
| Visits.lean | An exponential expected weight estimate given visit and gain estimates |
| Coupling.lean | Implications of a shared-line resampling coupling and a mark perturbation bound |
| Moments.lean | Ordered pairs by birth level, second moments, Cauchy-Schwarz and survival of the decreasing intersection |
| Bridge.lean | Conditional disproof for the actual sequence law from finite generation moment estimates on an enlarged probability space |

The direct target is RandomChords.Model.blackTerminatesAS. The conditional theorem RandomChords.Model.not_blackTerminates_of_block_moments states the exact remaining hypotheses for this approach. The unconditional theorem RandomChords.Model.all_finite_positive proves positive survival probability for every finite horizon. That fact alone allows almost sure finite extinction.

The outstanding task is to realize the lineage, packets and separated descendants on the Poisson space and derive the hypotheses of the checked lemmas for that construction. In particular, the proof in Bridge.lean takes population counts, a projection to the draw sequence, the link to surviving addresses, and first and second moment estimates as inputs. The paper supplies the mathematical argument for those inputs. None is installed as an axiom. No full proof has been staged for LTS.

## Reproduction

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Run the following inside a shell with the matching Mathlib environment active, from this directory. The script writes only to a temporary build directory.

```sh
bash verify.sh
```

For the paper, run pdflatex twice on RandomChords.tex with standard TeX Live packages. The audit text contains the actual axiom listings from the Lean checks.
