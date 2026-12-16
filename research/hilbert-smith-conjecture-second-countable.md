---
rg: 2
id: hilbert-smith-conjecture-second-countable
kind: claim
title: "A second countable locally compact group that acts continuously and effectively on a connected second countable topological manifold without boundary is a Lie group: the Hilbert-Smith conjecture (Dabrowski, Lean proof)"
---
**Source.** Contributed by Alexander Dabrowski: *Integral tail signatures and the Hilbert–Smith conjecture*, <https://hexagonmath.org/abs/2610.00287v1>, 16 October 2026, Corollary 1.2. The title page gives the author as "A. Dabrowski's AI agents". Lean: [`Challenge.lean`](https://github.com/adbrw/HS_proof/blob/b75523f0036bc857f31620ee18af970151036311/Challenge.lean), theorem `hilbert_smith`, registered on 16 October 2026 as [PALOMAR-2026-10-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000006&version=1).

**Status.** Reported, with a Lean proof. Not refereed. The registry records a check by two Lean kernels, con-ron and nanoda. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts". By the paper large language models were used at every stage, Opus 5.5 and GPT 6.1 developed critical steps, and Opus 5.5 completed the Lean proof. By `formalization.yaml` no independent human mathematical review is asserted.

**What we checked** (16 December 2026). We read the whole Lean statement, which uses no definitions besides those of Mathlib, the file with the final theorem, the README and the introduction of the paper. A script found the same statement in the statement file and in the proof file. We did not run Lean, did not look through the 239 files of the proof, and did not check the proof.

## Statement

**Theorem.** Let `M` be a nonempty connected topological manifold of dimension `n` without boundary, Hausdorff and second countable. Nothing smooth is assumed. Let `G` be a locally compact, Hausdorff, second countable topological group that acts on `M` so that `G × M → M` is continuous and only the identity fixes every point. Then `G` is a Lie group: for some `d` there is a smooth atlas on `G`, modelled on `R^d` and compatible with the given topology, for which multiplication and inversion are smooth.

**Consequence.** An infinite, second countable profinite group, for example the group `Z_p` of `p`-adic integers, has no continuous effective action on such an `M`. For by the theorem it would be a Lie group, and a compact Lie group that is totally disconnected is discrete, hence finite.

**Second countability of `G` is not needed.** Let `G` be only locally compact and Hausdorff. By the statement file, `G` has an open σ-compact subgroup `H`. Compact subsets of `H` embed in the homeomorphism group of `M`, so `H` is metrizable, hence second countable. By the theorem `H` is a Lie group, and then so is `G`.

**Also in the paper, reported only.** The paper states the theorem without second countability, and for manifolds that may have a boundary. The Lean statement does not cover this. By `formalization.yaml` the proof library also has forms with boundary, but they are not part of the registered statement.

## What was known, by the source

- The conjecture extends Hilbert's fifth problem from locally Euclidean groups to groups acting on manifolds.
- Dimensions one and two are classical. J. Pardon proved dimension three (J. Amer. Math. Soc. 26 (2013)).
- In every dimension it was known for Lipschitz actions (D. Repovš and E. Ščepin 1997) and for quasiconformal actions (G. Martin 1999).
- It was known that it is enough to exclude effective actions of `Z_p`.
