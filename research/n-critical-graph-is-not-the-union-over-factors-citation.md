---
rg: 2
id: n-critical-graph-is-not-the-union-over-factors-citation
kind: route
title: "Import the registered Lean proof that the answer to Kourovka 20.66 is no (not run by us)"
target: n-critical-graph-is-not-the-union-over-factors
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Kourovka2066.kourovka_20_66` in [`lean/Challenge.lean`](https://github.com/arielbenavi/kourovka-20-66/blob/ed6b163b2759131cf8dc492a293d3159c6da0b56/lean/Challenge.lean), proved in [`lean/Solution.lean`](https://github.com/arielbenavi/kourovka-20-66/blob/ed6b163b2759131cf8dc492a293d3159c6da0b56/lean/Solution.lean), at commit `ed6b163b2759131cf8dc492a293d3159c6da0b56`; registry entry [PALOMAR-2026-12-10-000060](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000060&version=1). By the README the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.**

- `IsSchmidt p q G`: `G` is finite and not nilpotent, every subgroup other than `G` is nilpotent, the set of prime divisors of `|G|` is `{p, q}`, `p ≠ q`, and every Sylow `p`-subgroup is normal. `HasEdge G p q`: some subgroup of `G` is a Schmidt `(p, q)`-group.
- The theorem is the negation of: for all finite groups `Γ` in `Type` and all subgroups `A, B, C` with `AB = AC = BC = Γ`, and all `p, q`, `HasEdge Γ p q` holds if and only if `HasEdge` holds for `A`, `B` or `C`.
- So for some `Γ, A, B, C, p, q` the two sides differ. A subgroup of `A` is also a subgroup of `Γ`, and the same for `B` and `C`, so the right side always implies the left. Hence `Γ` has the edge and `A`, `B`, `C` do not.
