---
rg: 2
id: graham-pebbling-conjecture-is-false-citation
kind: route
title: "Import Gu's counterexample to Graham's pebbling conjecture (Lean proof, not run by us)"
target: graham-pebbling-conjecture-is-false
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `PebblingNumberConjecture.not_pebbling_number_conjecture` and `PebblingNumberConjecture.exists_counterexample_K2`, stated in [`Challenge.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/graham-pebbling/lean/Challenge.lean) and proved in [`Solution.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/graham-pebbling/lean/Solution.lean) from `PebblingLean.main_theorem`, at commit `1977c045ed5d2dc966952e7d06405c4764608010`. By `formalization.yaml` the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.** The statement file imports only Mathlib. Its definitions are, as it says, copied from the Formal Conjectures project.

- A distribution is a function from the vertices to the natural numbers. A move from `v` to `w` needs `A v ≥ 2` and an edge between `v` and `w`; it takes 2 from `v` and adds 1 at `w`. `IsReachable` allows any finite number of moves, also none.
- `PebblingNumber G` is the infimum, in the natural numbers, of the set of all `n` such that every distribution of exactly `n` pebbles reaches every vertex. In Lean this infimum is 0 if the set is empty. In the second theorem the values are `2`, `2^D` and a number above `2^(D+1)`, none of them 0, so all three sets are nonempty and the infimum is the least element.
- The second theorem gives a finite vertex type `W`, a connected graph `H` on it and a number `D` with the three relations of the claim. `⊤` on `Fin 2` is `K_2`, and `□` is Mathlib's Cartesian product. Since `K_2` is connected, the conjectured inequality fails for `K_2` and `H`.
