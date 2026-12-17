---
rg: 2
id: amenable-pieces-of-models-obey-a-nonregular-bound
kind: claim
title: "In some MF group all matrix models obey a norm bound on an amenable subgroup that the regular representation of this subgroup violates"
refuted_by:
  - mf-groups-have-models-containing-the-regular-one
---

**REFUTED** by `mf-groups-have-models-containing-the-regular-one`.

**Statement.** There are a countable MF group `G`, an amenable subgroup `H`, an element `x` of `C[H]` and a number `b < ||x||` (norm in `C*(H)`) such that `limsup ||φ_k(x)|| ≤ b` for every sequence of maps `φ_k : G → U(n_k)` that is asymptotically multiplicative in the operator norm.

**Why it was wanted.** Such a bound would be an honest first step on the way to a group that isn't MF: something that matrices must obey on a small, well understood piece, before the rest of the group is used against it. See `non-mf-via-bounds-on-amenable-subgroups`.
