---
rg: 2
id: some-group-forces-an-irrational-rank-ratio
kind: claim
title: "Some group with a nontrivial central mark forces, in all tracial factor representations with this mark, an equation without rational solutions between the ranks of projections from its finite subgroups"
refuted_by:
  - finite-subgroup-rank-equations-have-rational-points
---

**REFUTED** by `finite-subgroup-rank-equations-have-rational-points`.

**Statement.** There are a countable group `G`, a central element `z` of finite order `m ≥ 2`, a number `ζ` with `ζ^m = 1`, finite subgroups `F_1, ..., F_k` that contain `z`, projections `p_i` in the part of `C[F_i]` where `z` is `ζ`, and a set `Σ` in `[0,1]^k` without a rational point, such that the normalized ranks of `p_1, ..., p_k` form a point of `Σ` in every tracial factor representation of `G` with `z = ζ`.

**Why it was wanted.** Ranks of matrices are integers. So an equation such as `2r² = n²`, forced by the relations, would exclude all matrices, and repeating a near-representation would not help. See `non-mf-via-an-equation-for-ranks-without-integers`.
