---
rg: 2
id: hilbert-smith-conjecture-holds-via-dabrowski
kind: route
title: "Dabrowski: a registered Lean proof for second countable groups and manifolds (not run by us)"
target: hilbert-smith-conjecture-holds
requires: []
---
**By citation**, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Paper.** Alexander Dabrowski, *Integral tail signatures and the Hilbert–Smith conjecture*, <https://hexagonmath.org/abs/2610.00287v1>, 16 October 2026, Corollary 1.2. Not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". By the paper large language models were used at every stage, Opus 5.5 and GPT 6.1 developed critical steps, and Opus 5.5 completed the Lean proof. By `formalization.yaml` no independent human mathematical review is asserted.

**Lean.** `hilbert_smith` in [`Challenge.lean`](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/Challenge.lean), proved in [`Solution.lean`](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/Solution.lean) from `HSFormal.hilbertSmith`, at commit `b75523f0036bc857f31620ee18af970151036311`; registry entry [PALOMAR-2026-10-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000006&version=1). The entry permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to part 1.** The statement file imports only Mathlib and defines nothing of its own.

- `M` is in `Type` and is `T2Space`, `SecondCountableTopology`, `ConnectedSpace` (so nonempty) and `ChartedSpace (EuclideanSpace ℝ (Fin n)) M`. The last one gives charts from open sets that cover `M` to open sets of `R^n`; no compatibility is asked. This is a topological manifold without boundary.
- `G` is in `Type`, a group with `IsTopologicalGroup`, `LocallyCompactSpace`, `T2Space` and `SecondCountableTopology`.
- `ContinuousSMul G M` is continuity of `G × M → M`. `FaithfulSMul G M` says that two elements which act in the same way are equal; this is the same as: only 1 fixes every point.
- The conclusion gives `d` and a `ChartedSpace (EuclideanSpace ℝ (Fin d)) G` for the topology that `G` already has, with `LieGroup ... ∞ G`: the atlas is smooth, and so are multiplication and inversion.
- *Universes.* A second countable Hausdorff space has at most as many points as `R`, so every such `M` and `G` is isomorphic to one in `Type`.

**Part 2 follows from part 1.** Let `Z_p` act continuously on `M` with kernel `K`, a closed subgroup. If `K = 0`, then `Z_p` is a Lie group by part 1; it is compact and totally disconnected, so it is finite, which is false. So `K` is a nonzero closed subgroup, `K = p^k Z_p` for some `k`, and the action factors through the finite group `Z_p / p^k Z_p`.

**What we checked** (16 December 2026). We read the whole Lean statement, which uses no definitions besides those of Mathlib, the file with the final theorem, the README and the introduction of the paper. A script found the same statement in the statement file and in the proof file. We did not run Lean, did not look through the 239 files of the proof, and did not check the proof. The registry records a check by two Lean kernels, con-ron and nanoda.
