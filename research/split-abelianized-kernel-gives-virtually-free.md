---
rg: 2
id: split-abelianized-kernel-gives-virtually-free
kind: claim
title: "If G is a quotient B/R of a finitely generated virtually free group and B/[R,R] -> G splits, then G is virtually free"
---

**Theorem.** Let `B` be a group, `R` a normal subgroup and `G = B/R`. Suppose that the projection `B/[R,R] -> G` has a section that is a homomorphism.
1. For every `G`-module `M` the map `H^2(G;M) -> H^2(B;M)` is injective.
2. If `B` is finitely generated and virtually free, then `G` is virtually free, and so residually finite.

**What it is for.** Such a section writes new generators for `G` that satisfy the relations of `B`, and the relators in `R`, up to commutators of relators. So it turns a model of `G` with error `d` into a nearby one with error about `d^2`. If near-representations of `B` can be corrected with a linear loss, every model of `G` is close to a true representation. This would be a proof of stability by algebra alone. Part 2 says that over a virtually free base it only reaches groups that are residually finite, so it can't give a group that is stable and has no finite-dimensional representations.

**What it leaves open.** Bases `B` that are stable in the operator norm and carry degree-two classes with coefficients in `G`-modules.

**Status.** Proof in `split-abelianized-kernel-gives-virtually-free-proof`, by an AI agent; a second AI agent has read it, less closely than the pages it belongs to. No human expert has read it. We don't claim that the statement is new.
