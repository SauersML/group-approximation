---
rg: 2
id: hyperbolic-3-manifold-absorbs-iff-infinite-volume
kind: claim
title: The von Neumann algebra of a hyperbolic 3-manifold group, finitely generated and not abelian, absorbs a free factor exactly when the manifold has infinite volume
root: true
distinct_from:
  kleinian-factor-absorbs-iff-limit-set-not-sphere: that is the case without cusps, stated through the limit set; the volume form holds for every finitely generated group, also for fibre groups whose limit set is the whole sphere.
  three-manifold-factor-absorbs-iff-euler-negative: that is the statement for all 3-manifold groups; this is its form for hyperbolic manifolds.
---

**Theorem.** Let `N = H^3/G` be a complete orientable hyperbolic 3-manifold whose fundamental group
`G` is finitely generated and not abelian. Then

```text
L(G) = L(G * Z)     if and only if     N has infinite volume.
```

If `N` has infinite volume, `L(G) = L(G * F_n)` for all `1 <= n <= infinity`.

Think of a manifold of infinite volume as one with room at infinity: it has an end that is not a cusp. The theorem
says that this room is exactly what lets the operator algebra swallow a free factor.
In a manifold of finite volume every end, if there is one, is a cusp, and the algebra does not absorb.

**Known before.** For free groups absorption is the isomorphism of all free group factors
(`free-group-factors-are-all-isomorphic`). For closed surface groups and for some amalgams over a cyclic
subgroup it follows from work of Shlyakhtenko (arXiv:2609.11074 and arXiv:2610.19590). The
exact statements are in `three-manifold-factor-absorbs-iff-euler-negative`.

**The two assumptions.** Abelian groups (`1`, `Z`, `Z^2`) have quotients of infinite volume and do
not absorb, since `L(G)` is abelian. Finite generation is used to have a compact core; for infinitely generated `G`,
whose quotient always has infinite volume, the question is open here.

**Volume and not limit set.** The fibre group of a closed hyperbolic manifold that fibres over
the circle has the whole sphere as limit set, but its quotient has infinite volume, and its
algebra absorbs.
