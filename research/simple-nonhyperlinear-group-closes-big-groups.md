---
rg: 2
id: simple-nonhyperlinear-group-closes-big-groups
kind: claim
title: If a countable infinite simple group H is not hyperlinear, then Sym(N), U(l^2), Homeo of the Cantor set, Aut of Lebesgue space and U(L(H)) have no nontrivial homomorphism to a locally hyperlinear group
distinct_from:
  big-groups-have-no-maps-to-hyperlinear-groups: that is the case where H is the unit group of the binary Leavitt algebra, and depends on the proof that this group is not hyperlinear; this is the implication for every H, proved in full from the cited theorems and with no input about a particular group.
---

A countable group is *hyperlinear* if it embeds in the unitary group of a tracial ultraproduct of matrix algebras; equivalently, if it has approximate homomorphisms to finite-dimensional unitary groups, in the normalized Hilbert--Schmidt norm, with normalized trace near 0 off the identity. Call a group *locally hyperlinear* if all its countable subgroups are hyperlinear.

**Statement.** Let `H` be a countable, infinite, simple group that is not hyperlinear. Let `Gamma` be one of the following groups, without topology.

1. `Sym(N)`, all permutations of a countable infinite set.
2. `U(l^2)`, all unitary operators on a separable infinite-dimensional Hilbert space.
3. `Homeo(C)`, all homeomorphisms of the Cantor set.
4. `Aut([0,1], lambda)`, all measure-preserving automorphisms modulo null sets.
5. `U(L(H))`, the unitary group of the group von Neumann algebra of `H`, which is a separable II_1 factor.

Then every homomorphism from `Gamma` to a locally hyperlinear group is trivial. No continuity is assumed.

**Which targets are covered.** Unitary groups of finite von Neumann algebras `(N, tau)`, `tau` a faithful normal tracial state, that have a trace-preserving embedding in a tracial ultraproduct of matrix algebras, metric ultraproducts of finite symmetric groups with the normalized Hamming metric, compact Hausdorff groups, groups of invertible matrices of finite size over fields, and residually finite groups. Section 3 of the proof shows that these are locally hyperlinear.

**What does not follow.** This gives no nonhyperlinear group. Item 5 depends on `H`; items 1 to 4 do not mention `H`, so for them one such group is enough.
