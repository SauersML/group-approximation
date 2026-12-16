---
rg: 2
id: nilpotent-qi-cancels-euclidean-factors
kind: claim
title: If G x R^m and H x R^m are quasi-isometric simply connected nilpotent Lie groups and the asymptotic cone of G has no Euclidean factor, then G and H are quasi-isometric
---
**Theorem.** Let `G` and `H` be simply connected nilpotent Lie groups and `m >= 0`. Suppose that the first layer of the asymptotic cone of `G` (a Carnot algebra) contains no nonzero central element. If `G x R^m` and `H x R^m` are quasi-isometric, then `G` and `H` are quasi-isometric.

In words: if two such groups look the same from far away after a flat direction has been added to both, they looked the same before.

The condition says that the cone of `G` does not split off a line. It is not enough that `G` itself does not split off a line. For example `l_{5,5}` (`[a,b] = c`, `[a,c] = e`, `[b,d] = e`) does not split, but its cone does, because the cone forgets `[b,d]`. We do not know whether the theorem holds without the condition.

**Example.** The cone of `l_{5,6}` and of `l_{5,7}` is the model filiform group of dimension 5, which satisfies the condition. By `nilpotent-l56-and-l57-are-not-quasi-isometric`, the groups `l_{5,6} x R^m` and `l_{5,7} x R^m` are not quasi-isometric, for every `m`. Their real cohomology rings are isomorphic, so the theorems of Shalom and Sauer do not separate them.

We searched the web and arXiv (2026-12-16) and found no earlier statement. The proof is short, and it may be known to experts.
