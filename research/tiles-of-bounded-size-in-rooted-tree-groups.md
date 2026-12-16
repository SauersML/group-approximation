---
rg: 2
id: tiles-of-bounded-size-in-rooted-tree-groups
kind: claim
title: In a group acting faithfully on a rooted tree with at most q children per vertex, any m elements lie in a tile of size at most q^(m-1)
distinct_from:
  every-group-is-monotileable: that asks for some finite tile around a finite set, in all groups; this bounds its size by the number of elements alone, for a class of groups.
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `Tc`, `c ∈ C`. (With left translates `cT` one gets the same statements: pass to inverses.)

## Statement

Let `q ≥ 2`, and let `G` act faithfully by automorphisms on a rooted tree in which every vertex has at most `q` children. Then any `m ≥ 1` elements of `G` lie in a tile of `G` with at most `q^{m−1}` elements.

The bound does not depend on how far apart the `m` elements are.

## Consequences

1. **Linear groups.** For every finitely generated group `G` of matrices over a field there is a constant `q` such that any `m` elements of `G` lie in a tile with at most `q^{m−1}` elements.
2. **Residually finite p-groups.** If the finite quotients of `G` that are `p`-groups separate its elements, the bound is `p^{m−1}`. So it is `2^{m−1}` for free groups, right-angled Artin groups, finitely generated torsion-free nilpotent groups, the lamplighter group `Z/2 ≀ Z` and Grigorchuk's group.
3. **Local version.** If every finitely generated subgroup of `G` satisfies the bound, so does `G`.

**Sharp for every prime q.** Let `q = p` be prime. In the cyclic group `Z/p^{m−1}` the `m` elements `0, 1, p, p^2, …, p^{m−2}` lie in no tile except the whole group, see `tile-sizes-in-abelian-groups`. For single groups it can be far from sharp: in free groups of rank at least 2, `m + 2` elements suffice (`general-type-hyperbolic-actions-are-monotileable`, from its proof).

**Idea.** Let a subgroup `H` of index at most `q` cut the set into pieces that lie in different cosets. Move all pieces into `H`, on top of each other, so that they share one element. The union has fewer elements than before. A tile of `H` around the union, copied into every coset, is a tile of `G`.

**Literature.** That residually finite groups are monotileable is classical. We found no earlier bound by the number of elements alone (this graph and one web search, 2026-12-16).
