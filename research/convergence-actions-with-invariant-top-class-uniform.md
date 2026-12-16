---
rg: 2
id: convergence-actions-with-invariant-top-class-uniform
kind: claim
title: If the boundary of a convergence action has cohomology only in degree n-1 with an invariant line, then a group of homological dimension n acts cocompactly on triples and is hyperbolic
---

**Idea.** A convergence group acts properly on the space of distinct triples of its boundary. The cohomology with
compact supports of that space is determined by the cohomology of the boundary. So the group and the
cohomology of the boundary together decide whether the quotient is compact, and compact means hyperbolic.

**Setting.** `k` is a field, `n >= 3`, and `B` is a compact metrizable space with at least three points.
`Theta(B)` is the space of ordered triples of distinct points of `B`. A group acts on `B` as a *convergence group* if
its action on `Theta(B)` is properly discontinuous, *uniformly* if `Theta(B)/Gamma` is also compact, and *minimally* if
every orbit in `B` is dense. `H^*(B; k)` is Cech cohomology and `hd_k` is homological dimension over `k`.

Let `Gamma` be a torsion-free group acting on `B` as a convergence group. In parts 1 to 3 assume that the action is minimal,
that `B` is connected and that `H^i(B; k) = 0` for `i` different from `0` and `n-1`. Put `V = H^(n-1)(B; k)`.

1. **Formula.** If `hd_k(Gamma) <= n`, then for every `k Gamma`-module `A`, with associated local system on the quotient,
   `H_c^0(Theta(B)/Gamma; A) = H_n(Gamma; V tensor_k A)`.
2. **Invariant line.** Suppose that `hd_k(Gamma)` is finite and that `V` contains a `Gamma`-invariant line. Then
   `hd_k(Gamma) <= n`, with equality if and only if the action is uniform. In that case `Gamma` is word-hyperbolic and `B` is
   equivariantly homeomorphic to its Gromov boundary. If `k` is a finite field, "contains an invariant line" may be replaced by "is
   nonzero and finite-dimensional".
3. **Poincare duality groups.** Let `Gamma` be a Poincare duality group of dimension `n` over `k`. The following are equivalent:
   (a) `V` contains a `Gamma`-invariant line; (b) the action is uniform; (c) `Gamma` is word-hyperbolic and `B` is equivariantly
   homeomorphic to its Gromov boundary. In this case `dim V = 1`. Conversely, if `dim V = 1` and the action is uniform, then `Gamma` is a
   Poincare duality group of dimension `n` over `k`.
4. **Spheres.** Let `B = S^(n-1)`; minimality is not assumed. If the integral cohomological dimension `cd(Gamma)` is
   finite, then `cd(Gamma) <= n`, with equality if and only if the action is uniform. In that case `Gamma` is hyperbolic with
   boundary `S^(n-1)`.

**Status.** Proved in `convergence-actions-with-invariant-top-class-uniform-proof`. The passage from "uniform" to
"hyperbolic" is Bowditch's theorem.

**What it does not need.** No finiteness condition on `Gamma` beyond the stated dimension, no local connectivity of `B`,
no hypothesis on cut points, and no information on parabolic elements.

**Sharpness.**
- For a closed 3-manifold obtained by gluing hyperbolic pieces along tori, the group acts on a
  tree-like union of 2-spheres. There `V` is infinite-dimensional without an invariant line, and the action is not uniform.
- In part 3, (b) does not imply (a) for duality groups in the wider sense of Bieri and Eckmann. Glue three hyperbolic 3-manifolds
  with totally geodesic boundary along one common boundary surface. The group is hyperbolic, and `V` is infinite-dimensional without
  an invariant line.
- A closed surface group acts on `S^2` through a Cannon--Thurston map. The action is minimal and not uniform, and the
  cohomological dimension is 2.

**Literature.** The converse direction, from hyperbolic Poincare duality groups to boundaries that are cohomology spheres,
is due to Bestvina and Mess. Searches of this graph, arXiv and the web on 2026-12-16 found no earlier source for the criterion.
They were not exhaustive.

**Used by** `pd3-group-is-hyperbolic-iff-convergence-group-on-s2`.
