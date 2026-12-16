---
rg: 2
id: no-free-absorption-when-first-betti-vanishes
kind: claim
title: L(G) and L(G * Z) are not isomorphic for sofic finitely presented G with zero first L2-Betti number, property (T) groups, and products
distinct_from:
  first-l2-betti-positive-iff-free-absorption: that is the open equivalence; this collects the cases in which vanishing of the first L2-Betti number is known to forbid absorption.
  cartan-algebras-are-strongly-one-bounded: that bounds entropy from a Cartan subalgebra; this uses vanishing L2-cohomology, property (T), primeness and normalizers.
---

Let `G` be an infinite countable group. Then `L(G)` is not isomorphic to `L(G * Z)` in each of
the following cases.

1. `G` is finitely presented and sofic, and `beta_1^(2)(G) = 0`.
2. `G` has Kazhdan's property (T).
3. `G = A x B` with `A` and `B` infinite.
4. `G` has an infinite amenable normal subgroup.

In all four cases `beta_1^(2)(G) = 0`. So these are tests that the equivalence in
`first-l2-betti-positive-iff-free-absorption` passes.

**Which invariant sees it.** In case 1 it is free entropy dimension, in the form of
strong 1-boundedness. Soficity enters twice: matrix models have to exist, and the
relations of `G` have to satisfy the determinant conjecture. Case 1 is due to
Shlyakhtenko. Cases 2,
3 and 4 need no matrix models at all, so they also hold for nonsofic and nonhyperlinear
groups. There `L(G * Z)` is told apart by three structural facts on free products: no
property (T), prime, and no diffuse amenable subalgebra whose normalizer generates
everything.
