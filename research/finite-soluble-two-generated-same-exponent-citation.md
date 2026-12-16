---
rg: 2
id: finite-soluble-two-generated-same-exponent-citation
kind: route
title: "Import the registered Lean proof of the soluble case of Kourovka 20.49 (not run by us)"
target: finite-soluble-two-generated-same-exponent
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Kourovka.Problem20_49.kourovka_20_49.variants.solvable` in [`Challenge.lean`](https://github.com/XLHsy/palomar-erdos-1048/blob/59e1d13f56280b6fac35e1f5e7ff1bc10a2bcbd7/kourovka_20_49/Challenge.lean), proved in [`Solution.lean`](https://github.com/XLHsy/palomar-erdos-1048/blob/59e1d13f56280b6fac35e1f5e7ff1bc10a2bcbd7/kourovka_20_49/Solution.lean), at commit `59e1d13f56280b6fac35e1f5e7ff1bc10a2bcbd7`; registry entry [PALOMAR-2026-12-14-000017](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000017&version=1). By the entry the proof uses only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.**

- For every group `G` in `Type` that is finite and soluble there are `a b : G` with `Monoid.exponent (Subgroup.closure {a, b}) = Monoid.exponent G`. Every finite group is isomorphic to one in `Type`.
- `Monoid.exponent` is the least positive `n` with `g ^ n = 1` for all `g`, and 0 if there is none. For a finite group there is one, so it is the usual exponent.
