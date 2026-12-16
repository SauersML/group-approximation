---
rg: 2
id: four-connected-toroidal-graphs-are-hamiltonian-citation
kind: route
title: "Import Gu's theorem on 4-connected graphs on the torus (Lean proof, not run by us)"
target: four-connected-toroidal-graphs-are-hamiltonian
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `GrunbaumNashWilliams.toroidal_four_connected_hamiltonian`, stated in [`Challenge.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/grunbaum-nash-williams/lean/Challenge.lean) and proved in [`Solution.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/grunbaum-nash-williams/lean/Solution.lean) from `GNW.grunbaum_nash_williams_top`, at commit `1977c045ed5d2dc966952e7d06405c4764608010`. By `formalization.yaml` the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.** The statement file imports only Mathlib and defines nothing of its own.

- `G` is a `SimpleGraph` on a finite type `V` with more than 4 elements. For every set `S` of fewer than 4 vertices the graph induced on the complement of `S` is connected. This is 4-connectedness.
- The torus is `UnitAddTorus (Fin 2)`, that is `R^2/Z^2`. The vertices lie at distinct points. Every edge, in each of its two directions, has an injective path between the points of its ends; the path of the other direction is the reversed one.
- No inner point of a path is a vertex, and an inner point of one path lies on no path of another edge. So the paths meet at most in common ends. This is a drawing without crossings, and every such drawing has these properties.
- `G.IsHamiltonian` is Mathlib's notion. It asks for a closed walk that is a cycle and visits every vertex, except when the graph has just one vertex. Here there are more than four, so there is a Hamilton cycle.
