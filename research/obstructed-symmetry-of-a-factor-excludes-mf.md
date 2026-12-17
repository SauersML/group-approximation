---
rg: 2
id: obstructed-symmetry-of-a-factor-excludes-mf
kind: claim
title: "A group is not MF when one of its elements acts on the factor of a normal subgroup as a symmetry that no matrix algebra has"
refuted_by:
  - locally-finite-group-with-an-obstructed-symmetry
---

**REFUTED** by `locally-finite-group-with-an-obstructed-symmetry`.

**Statement.** Let `G` be a countable group, `z` a central element of order 2, `K` a normal subgroup that contains `z`, and `q = (1-z)/2`. Suppose that `q L(K)` is a factor, and that there are `t` in `G` and `a` in `K` such that `Ad(t)` has the square `Ad(a)` on `q L(K)` and maps `a` to `-a`. Then `G` is not MF.

**Why it was wanted.** On a full matrix algebra such a symmetry doesn't exist, because all automorphisms are inner. See `non-mf-via-outer-symmetries-of-matrix-algebras`.
