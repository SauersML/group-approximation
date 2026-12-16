---
rg: 2
id: three-manifold-factor-absorbs-iff-euler-negative
kind: claim
title: For a finitely generated torsion-free 3-manifold group G, L(G) = L(G * Z) holds exactly when the Euler characteristic of G is negative
root: true
distinct_from:
  hyperbolic-3-manifold-absorbs-iff-infinite-volume: that is the case of hyperbolic manifolds, where the condition becomes infinite volume.
  first-l2-betti-positive-iff-free-absorption: that is the open question for all groups; this answers it for 3-manifold groups.
---

**Theorem.** Let `G` be the fundamental group of an orientable 3-manifold, finitely generated
and torsion-free.

- If `chi(G) < 0`, then `L(G) = L(G * F_n)` for all `1 <= n <= infinity`. The isomorphism can be
  chosen as close to the inclusion as one likes on any finite subset of `G`.
- If `chi(G) >= 0`, then `L(G)` and `L(G * Z)` are not isomorphic.

So one whole number decides whether the von Neumann algebra can swallow a free factor. (It is the Euler characteristic of
the group. For an aspherical compact manifold it is that of the manifold; a connected sum of two
aspherical ones has `chi(G) = chi(G_1) + chi(G_2) - 1`.) For infinite `G` the number `-chi(G)` is the first L2-Betti number of
`G`, so the theorem is the equivalence of
`first-l2-betti-positive-iff-free-absorption` for these groups.

**What the condition means.** `chi(G) < 0` holds in exactly two cases: `G` is a free product of two
nontrivial groups, or `G` is the group of a compact irreducible manifold with a boundary
component of genus at least 2. The second case contains one-ended groups, and groups with many
copies of `Z^2`, for example a hyperbolic piece with a boundary of genus 2 glued along incompressible tori to other
irreducible pieces.
Closed aspherical manifolds and knot complements have `chi = 0` and do not absorb.

**A question of Charlesworth, de Santiago, Hayes, Jekel, Kunnawalkam Elayavalli and Nelson.** Problem 1.2 of
arXiv:2305.19463 asks: if a group has positive first L2-Betti number, does its von Neumann algebra
have a finite index subalgebra that is a free product? For the groups of the
theorem the answer is yes, without passing to finite index, and one free factor can be
`L(Z)`. In general the question stays open.

Part of this was known. Free products need no proof. For the groups of closed surfaces
with negative Euler characteristic, and for many amalgams of a free group with another group over a
cyclic subgroup, the answer is yes by earlier work of Shlyakhtenko, listed below. The new cases are the other
one-ended groups. Examples are the groups of compact hyperbolic manifolds with nonempty totally geodesic
boundary: they do not split over any cyclic subgroup, so they are neither surface groups nor such
amalgams. (Searched 2026-12-16: our graph, arXiv, the web including Zenodo, for this question and
for absorption by one-ended groups. We found no earlier answer for these other groups.)

**Where each part comes from.**

- *Free products:* Shlyakhtenko, arXiv:2610.19590.
- *Some one-ended groups, before this page and by another method:* Shlyakhtenko. If `S` is a
  closed surface with `chi(S) < 0`, then `L(pi_1(S)) = L(F_r)` with `r = 1 - chi(S)` (arXiv:2609.11074v1,
  Corollary 1 and Theorem 4). An orientable interval bundle over `S` makes this a case of the theorem. If
  `g` in `F_n`, `n >= 2`, is not a proper power and `h` in `Gamma` has infinite order, then the amalgam of
  `F_n` and `Gamma` along `g = h` has the von Neumann algebra `L(F_2) * L(Gamma)`
  (arXiv:2610.19590v2, Proposition 7.1). This covers the doubles of `F_n` along `g`, and it
  can be iterated. Such an amalgam is a case of the theorem when it is a torsion-free 3-manifold group.
  In both cases absorption follows because all free group factors are isomorphic.
- *All one-ended groups with `chi < 0`:* a hyperbolic piece of the torus decomposition carries the
  cocycles, `decaying-cocycles-dense-for-cusped-kleinian-groups`; they extend to `G`, and
  `free-absorption-from-cocycles-seen-by-a-subgroup` applies.
- *`chi >= 0`:* strong 1-boundedness, `no-free-absorption-when-first-betti-vanishes`.

Our proof for one-ended groups does not use the theorem that all free group factors are isomorphic.
