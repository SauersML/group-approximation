---
rg: 2
id: hilbert-smith-conjecture-second-countable-citation
kind: route
title: "Import the registered Lean proof of the Hilbert-Smith conjecture for second countable groups and manifolds (not run by us)"
target: hilbert-smith-conjecture-second-countable
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `hilbert_smith` in [`Challenge.lean`](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/Challenge.lean), proved in [`Solution.lean`](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/Solution.lean) from `HSFormal.hilbertSmith`, at commit `b75523f0036bc857f31620ee18af970151036311`; registry entry [PALOMAR-2026-10-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000006&version=1). The entry permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.** The statement file imports only Mathlib and defines nothing of its own.

- `M` is in `Type` and is `T2Space`, `SecondCountableTopology`, `ConnectedSpace` (so nonempty) and `ChartedSpace (EuclideanSpace ℝ (Fin n)) M`. The last one gives charts from open sets that cover `M` to open sets of `R^n`; no compatibility is asked. This is a topological manifold without boundary.
- `G` is in `Type`, a group with `IsTopologicalGroup`, `LocallyCompactSpace`, `T2Space` and `SecondCountableTopology`.
- `ContinuousSMul G M` is continuity of `G × M → M`. `FaithfulSMul G M` says that two elements which act in the same way are equal; this is the same as: only 1 fixes every point.
- The conclusion gives `d` and a `ChartedSpace (EuclideanSpace ℝ (Fin d)) G` for the topology that `G` already has, with `LieGroup ... ∞ G`: the atlas is smooth, and so are multiplication and inversion.
- *Universes.* A second countable Hausdorff space has at most as many points as `R`, so every such `M` and `G` is isomorphic to one in `Type`.
