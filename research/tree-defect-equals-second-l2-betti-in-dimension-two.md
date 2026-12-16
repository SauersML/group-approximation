---
rg: 2
id: tree-defect-equals-second-l2-betti-in-dimension-two
kind: claim
title: "Question: for a finite aspherical presentation, is the least number of 2-cells one must break to reach a tree equal to b_2^(2)? If so, aspherical 2-complexes with b_2^(2) = 0 have sofic groups"
distinct_from:
  broken-2-cells-at-least-second-l2-betti-number: that proves one inequality for all presentations and equality for triangle-free right-angled Artin groups; this asks for equality for all aspherical ones.
  one-relator-groups-sofic: torsion-free one-relator groups are the case of one relator, where both numbers are zero.
---

**OPEN.** Let `P` be a finite presentation whose presentation complex is aspherical, and `G` its group. Is `td(P) = b_2^(2)(G)`? The tree defect `td` is defined in
`broken-2-cells-at-least-second-l2-betti-number`: the least number of 2-cells per vertex that stay broken when every edge of the Cayley complex may be replaced by another path.

**Why it matters.**
- A positive answer would make every group with a finite aspherical 2-complex and `b_2^(2) = 0` sofic, because defect zero gives finite models (Son, arXiv:2610.02213v3, Proposition 3.2). This would contain Son's theorem on
  torsion-free one-relator groups.
- It would fit what is known on the other side. The non-sofic group with a finite aspherical 2-complex of Sandhu and Thom (arXiv:2610.24836v1) has far more relators than generators, so positive Euler characteristic and
  `b_2^(2) > 0`.
- A positive answer would also answer Gaboriau's question on cost for these groups: every infinite group with a finite aspherical 2-complex would have cost `1 + b_1^(2)` (`few-broken-2-cells-make-a-group-cheap`). So this question is at least as
  hard, and a group with a finite aspherical 2-complex and larger cost would answer it negatively. For random groups in the few-relator model the cost is asymptotically almost surely `1 + b_1^(2)` (Donoso-Echenique and Silva, arXiv:2610.29502v1, Theorem A), which fits.
- A negative answer would be a group of dimension two that hides from L2-homology something that every tree picture must break.

**Evidence.** `td >= b_2^(2)` always. Equality holds
- for reducible presentations without proper powers, in particular one relator that is not a proper power (both are 0);
- for right-angled Artin groups of graphs without triangles, so for products of two free groups;
- for all virtually RFRS groups of dimension at most two with `b_2^(2) = 0`, with any finite presentation (`coherent-rfrs-2-groups-are-approximately-treeable`); in this class `td = 0` means coherent;
- for aspherical mapping tori with extra relators, among them hyperbolic groups with `b_2^(2) > 0` (`mapping-torus-presentations-have-sharp-tree-defect`).

**Table of examples in dimension two.** All presentations are finite and aspherical.

| Group | `b_2^(2)` | `td` | Equal? |
|---|---|---|---|
| torsion-free one-relator groups; reducible presentations without proper powers | 0 | 0 | yes (Son) |
| free-by-cyclic groups | 0 | 0 | yes |
| groups of dimension two with an infinite cyclic normal subgroup | 0 | 0 | yes: the quotient is virtually free (Bieri), so `amenable-kernels-keep-tree-defect-zero` applies |
| coherent virtually RFRS groups | 0 | 0 | yes |
| right-angled Artin groups of a connected graph `L` without triangles | `b_1(L)` | `b_1(L)` | yes |
| aspherical mapping tori of free groups with `j` more relators | `j` | `j` | yes |
| other virtually RFRS groups that are not coherent | positive | at least `b_2^(2)` | not known |
| other groups of graphs of free groups | at least 0 | at least `b_2^(2)` | not known |
| the group of Sandhu and Thom that is not sofic | positive | at least `b_2^(2)` | not known; it is no counterexample to the consequence for `b_2^(2) = 0` |
| infinite groups with property (T), if they have dimension two | `1 + b_2(G)` | at least `b_2^(2)` | not known |

So no example is known where the two numbers differ, and the groups that one would try first against the statement have `b_2^(2) > 0`.

**A reason, and what is missing.** `tree-defect-counted-by-rank` proves the statement in a weaker form: if edges are replaced by chains instead of words, and the damage is measured by a rank instead of a number of 2-cells, then the least damage is exactly `b_2^(2)` for every group with cost `1 + b_1^(2)`. So three steps are missing: the cost, the way from a small rank to few 2-cells, and the way from chains to words. Between `b_2^(2)` and `td` lies a number with a picture, the least density of 2-cells that meet every infinite 2-cycle (`infinite-2-cycles-and-the-linear-tree-defect`).

**Not true in dimension three:** torsion-free subgroups of finite index in `SL_3(Z)` have dimension three, `b_2^(2) = 0` and positive defect (`kazhdan-groups-have-positive-tree-defect`). This does not decide the question: an infinite group with property (T) and a finite 2-dimensional
`K(G,1)` has `b_2^(2) = 1 + b_2(G) >= 1`.

**A tool.** If all relators, or `|S| - 1` of them, have leading edges with different generators in an order, the answer is yes (`leading-edges-save-2-cells`). This is Gaussian elimination with pivots that are generators. In linear algebra over a skew field one can always reach a triangular form when `b_2^(2) = 0`; the question is whether the picture can
follow.

**First cases to try.**
1. A presentation with `|S|` generators where `|S| - 1` relators per vertex can be saved, although no order of the generators is visible. For an aspherical presentation of an infinite group with `b_1^(2) = 0` this is what equality means:
   `b_2^(2) = |R| - |S| + 1`.
2. Small cancellation presentations with more relators than generators.
3. Two-dimensional groups with `b_2^(2) = 0` that are not known to be sofic.

**A caution.** For `b_2^(2) > 0` the number `td(P)` could depend on the chosen basis of relators, also among aspherical presentations of one group. If it does, the right question is whether some aspherical presentation has `td(P) = b_2^(2)(G)`. The heart of
the matter is the case `b_2^(2) = 0`, where `td(P) = 0` does not depend on `P`.

**Status.** Open. Searches of 2026-12-16 found no source that asks this; they were not exhaustive.
