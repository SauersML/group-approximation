---
rg: 2
id: every-pd3-group-is-a-3-manifold-group
kind: claim
root: true
title: Every finitely presented three-dimensional Poincare duality group is the fundamental group of a closed aspherical 3-manifold (Wall's question)
---

**OPEN.** Does Poincare duality in dimension 3 already know the 3-manifold? In dimension 2 the answer is yes: Poincare duality groups are
surface groups (Eckmann, Mueller, Linnell).

**Status (2026-12-16).** It is Problem 3.38 of the 2026 problem list *K3* and goes back to Wall and Scott. We found no proof and no
counterexample on this graph, in OpenAI's list or on the web. The searches were not exhaustive.

**Known.**
- Word-hyperbolic groups: yes, by Cannon's conjecture (`torsion-free-cannon-conjecture-holds`) and Bestvina--Mess.
- Groups with a nontrivial cyclic normal subgroup: yes (Bowditch).
- It is enough to find a finite-index subgroup that is a 3-manifold group (geometrization).
- Virtually compact special groups: yes, `virtually-special-pd3-groups-are-3-manifold-groups`.
- Finitely presented virtually RFRS groups: yes, under the condition named in `virtually-rfrs-pd3-groups-are-3-manifold-groups`.
- Groups without `Z^2` that act properly and cocompactly on a CAT(0) space: yes, by Kapovich--Kleiner (Groups Geom. Dyn. 1 (2007),
  Theorem 2) and Cannon's conjecture.
- No Poincare duality group of dimension 3 has property (T): `no-pd3-group-has-property-t`.
- Groups that act on `S^2` as convergence groups: yes, `pd3-group-is-hyperbolic-iff-convergence-group-on-s2`.

**What is left.** By `pd3-is-3-manifold-iff-pieces-relatively-hyperbolic` the question is equivalent, after passing to a subgroup of index 2 if
necessary, to one statement about curvature: the atoroidal pieces of the torus decomposition are hyperbolic relative to their boundary subgroups. This is Hope 5.1 in
Wall's survey of 2004. The other half of the question, Hope 5.2, holds for boundary tori since Cannon's conjecture is proved.

**The atoroidal case.** Let `Gamma` have no subgroup `Z^2`. By `pd3-group-is-hyperbolic-iff-convergence-group-on-s2` it is enough to
construct a minimal convergence action on a continuum `B` with `H^i(B; F_2) = 0` for `i` not in `{0, 2}` and with a nonzero fixed class in
`H^2(B; F_2)`. Conversely, a positive answer gives such an action.

The other form of the question is whether every such `Gamma` is hyperbolic. By `pd-groups-hyperbolic-iff-bounded-flows-bound` this asks
whether every bounded flow on `Gamma` is a boundary.

**A test in dimension four.** Suppose that a hyperbolic Poincare duality group `D` of dimension 4 maps onto `Z` with kernel `K` a finitely
presented Poincare duality group of dimension 3. Then `K` answers Wall's question in the negative. Indeed `K` contains no `Z^2`. If it were a 3-manifold group, the
manifold would be hyperbolic by geometrization, and by Mostow rigidity some power of the element that generates `D` over `K` would act on `K` as an
inner automorphism. That gives a `Z^2` in `D`, which is impossible. For such `D` all L2-Betti numbers vanish (Lueck's mapping torus theorem), so its
Euler characteristic is zero. There is a partial converse. If a hyperbolic Poincare duality group `D` of dimension 4 is RFRS and has Euler
characteristic zero, then all its L2-Betti numbers vanish by OpenAI's Singer theorem in dimension four, and by Theorem 5.9 of
arXiv:2506.14666 a subgroup of finite index maps onto `Z` with kernel a Poincare duality group of dimension 3. We do not know whether a
hyperbolic Poincare duality group of dimension 4 can have Euler characteristic zero.

## Attempts

**1. A boundary from functions of finite 3-energy (op-twodim, 2026-12-16).** *Tried:* OpenAI's four-dimensional Singer paper builds a boundary
from a function on the Cayley graph whose gradient is in l^2 and is not a limit of gradients of finitely supported functions. For
closed hyperbolic 3-manifold groups such functions exist in l^p exactly for `p > 2`. So take `p = 3` and assume that one exists. The edge lengths
`lambda` of the resulting compactification are in l^3. *What survives:* three generic level cuts meet in finitely many cells, because
`sum |dF| |dF'| |dF''|` is finite. A translated cut has small area: `sum |df(e)| lambda(ge)^2 -> 0` as `g` leaves finite sets, because l^3 and
l^(3/2) are dual. *Where it breaks:* (a) Lemma 3.3 there needs that two cuts meet in finitely many cells. For `p = 3` two cuts meet in a curve that may be
infinite, so a box may have infinitely many components, and nearby points of the group need not be joined by paths near the
boundary. (b) Lemma 4.1 there bounds the diameter of a cut by its length. For `p = 3` only the area is small, and a surface of small
area can have large diameter. So the convergence property is not proved. *What would revive it:* a bound for the diameter of level surfaces of a
3-harmonic function by their area, or another reason why boxes have finitely many components. Local connectivity and cut points, which
take up half of that paper, would not be needed.

**2. Finite covers (op-twodim, 2026-12-16).** *Tried:* vanishing of the first L2-Betti number and Kielak's fibring theorem. *Where it breaks:* it needs many finite
quotients. Whether a Poincare duality group of dimension 3 can be simple is an open question in Hillman's list (arXiv:1608.01407, question 15). *What would revive it:* a proof that
atoroidal Poincare duality groups of dimension 3 act properly and cocompactly on CAT(0) cube complexes. With a virtually special action the
answer is yes, also when there are tori: `virtually-special-pd3-groups-are-3-manifold-groups`.

**3. What would a non-hyperbolic group without `Z^2` look like? (op-twodim, 2026-12-16).** *Tried:* find a property that every Poincare duality group
of dimension 3 has and that such a group would break. *What came out:* `non-hyperbolic-pd3-groups-act-unboundedly-on-l1`. The best fillings of
loops, rescaled, converge to a cycle `S` with coefficients in an `L^1`-space, calibrated by a bounded cocycle, and `S` is dual to an action
with unbounded orbits. This excludes property (T), but a non-hyperbolic group passes the test instead of breaking it. *Where it stops:* geometrically
`S` is a measured family of area-minimizing surfaces with relatively small boundary, so one expects amenable planes. In a 3-manifold,
if the surfaces were disjoint, they would form a measured lamination carried by a finite branched surface, whose finitely many weight equations
have rational solutions, and a closed surface of Euler characteristic zero would appear. For groups of finite
2-complexes such a lamination was found by L. Mosher and U. Oertel, *Spaces which are not negatively curved*, Comm. Anal. Geom. 6 (1998): if the
complex is not negatively curved, a compact measured lamination of Euler characteristic zero maps to it, with leaves of least area (we have read the review
Zbl 0915.53020, not the paper). Here different surfaces of the family may
cross, and nothing makes the family finite-dimensional. *What would revive it:* a way to cut and reglue crossing surfaces that keeps them
minimal, for the action of a duality group on a 3-dimensional complex; or a proof that the stabilizer of a wall in the resulting space with
measured walls is infinite. Kapovich and Kleiner avoid the crossings in CAT(0) spaces: they choose flats whose boundary
circles do not cross, and get a small action on an R-tree.
