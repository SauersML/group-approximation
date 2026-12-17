---
rg: 2
id: some-tree-group-has-a-regular-invisible-projection
kind: claim
title: "Some group that acts on finitely many trees with amenable common stabilizers has a nonzero projection over its full C*-algebra that is 0 in the regular representation"
refuted_by:
  - tree-groups-have-no-regular-invisible-projections
---

**REFUTED** by `tree-groups-have-no-regular-invisible-projections`.

**Statement.** There are a countable group `G` that acts on trees `X_1, ..., X_m` with amenable common stabilizers of vertices `x_1, ..., x_m`, and a projection `r ≠ 0` in a matrix algebra over `C*(G)` that the regular representation sends to 0.

**Why it was wanted.** Such a projection comes from a spectral gap that holds in all unitary representations and that no trace sees. If conjugation on matrices saw it too, it would show that the group is not MF, without property (T): see `non-mf-via-a-gap-the-regular-representation-misses`.
