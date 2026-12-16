---
rg: 2
id: four-dimensional-surgery-fails-for-free-groups
kind: claim
title: "Reported: topological surgery in dimension four fails for every nonabelian free group of finite rank (Goel)"
---
**Source.** Contributed by Dave Goel: *The Four-Dimensional Topological Surgery Conjecture Is False*, <https://hexagonmath.org/abs/2612.02018v1>, 14 December 2026; also <https://doi.org/10.5281/zenodo.25187086>.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. Hexagon marks it "A mix of human-written and AI-generated text. Human understanding: some parts"; the source says that the work was done overwhelmingly by AI models steered by the author, who takes responsibility for it. No Lean proof yet: the source announces one for version 2.

**What we checked** (16 December 2026). We read Theorems 1.1 to 1.3 and the introduction. We did not check the proof.

## Statement

For every `n ≥ 2` there are a compact connected oriented smooth four-manifold `D` with boundary `S`, a finite Poincaré pair `(P, S)` with `P` homotopy equivalent to the classifying space of the free group `F_n`, and a 2-connected normal map of degree one from `(D, S)` to `(P, S)` that is the identity on `S` and has vanishing Wall obstruction in `L_4(Z[F_n])`, such that no compact oriented topological four-manifold with boundary `S` is homotopy equivalent to `P` (Theorem 1.3).

An explicit link stands behind it: for every `n ≥ 2` a good boundary link with `n` components that is not freely slice.

For `F_0` and `F_1 = Z` surgery holds (Freedman; Freedman-Quinn, as cited there).

The paper builds on three preprints of OpenAI of 24 September 2026. One of them shows that `F_2` is not good, so that surgery and the five-dimensional s-cobordism theorem cannot both hold for all groups (`free-groups-are-not-good-for-disk-embedding`). The new part is that surgery alone fails.

## What it gives us

- With `amenable-groups-are-good-in-dimension-four`: surgery works for amenable fundamental groups and fails for nonabelian free groups, if both reports hold.
- A proof about four-manifolds with a nonabelian free fundamental group cannot use surgery as a tool.
