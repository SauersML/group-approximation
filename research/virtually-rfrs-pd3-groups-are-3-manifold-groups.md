---
rg: 2
id: virtually-rfrs-pd3-groups-are-3-manifold-groups
kind: claim
title: Given vanishing of the first L2-Betti number of finitely presented PD3 groups, every finitely presented virtually RFRS PD3 group is a 3-manifold group
---

Let `G` be a finitely presented Poincare duality group of dimension 3 over `Z` with a finite-index subgroup that is RFRS (residually
finite rationally solvable), for example a virtually special one. Then `G` is the fundamental group of a closed aspherical
3-manifold, and this manifold is virtually fibred over the circle.

**The one step that rests on a new preprint.** The proof uses that the first L2-Betti number of a finitely presented Poincare duality
group of dimension 3 is zero. OpenAI's *The Singer conjecture in dimension four* (25 September 2026, `singer-conjecture-in-dimension-four`) states the vanishing in formal
dimension four only. The preprint hexagon:2611.01043 (25 November 2026, written by AI systems, not refereed) proves in its Theorem B,
given OpenAI's argument, that the vanishing holds in every formal dimension at least 3. It credits the observation to a public comment
of 10 October 2026. The point is that Sections 3 to 10 of OpenAI's paper use the dimension only
through five properties of the group: it is finitely presented, torsion-free and one-ended, `H^2(G; F_2 G) = 0`, and it does not split over a
finite or two-ended subgroup. All five hold for finitely presented Poincare duality groups of dimension 3. We went through those sections for references to
the complex, to duality and to dimension four, and found only one more: the last paragraph of Section 10 uses
duality to pass from degree one to the other degrees, which is not needed here. We did not re-read every proof with dimension 3 in mind.

**What remains without that step.**
- *RFRS groups whose first L2-Betti number is known to vanish.* This is Theorem 5.8 of Fisher--Italiano--Kielak itself.
- *Hyperbolic groups.* No fibring is needed: use `torsion-free-cannon-conjecture-holds` and Bestvina--Mess.
- *Groups without `Z^2` that act properly and cocompactly on a CAT(0) space*, and groups with a finite-index subgroup of
  this kind, in particular virtually compact special groups without `Z^2`. They are hyperbolic by M. Kapovich and B. Kleiner, *The weak hyperbolization conjecture for 3-dimensional CAT(0) groups*, Groups Geom. Dyn. 1
  (2007), Theorem 2. So they are closed hyperbolic 3-manifold groups.
- In the last two cases, that the manifold is virtually fibred is Agol's theorem.
- *Virtually compact special groups, with or without `Z^2`.* They are 3-manifold groups by `virtually-special-pd3-groups-are-3-manifold-groups`, whose
  proof uses no L2-Betti numbers. So for them the condition is not needed. Virtual fibring then follows from Agol's theorem on RFRS groups
  (arXiv:0707.4522).
- *What needs the step*, as far as we know: RFRS groups that are not known to be virtually compact special, to act on a CAT(0) space without `Z^2`, to be
  hyperbolic, or to have a nontrivial cyclic normal subgroup (Bowditch).

**Status.** This is two known results put together, in `virtually-rfrs-pd3-groups-are-3-manifold-groups-proof`. The main one is Theorem 5.8 of
Fisher--Italiano--Kielak, arXiv:2506.14666. We did not find the combination stated elsewhere. We read the nearest places on
2026-12-16: Theorem 5.8 of arXiv:2506.14666, Section 4 of Kielak's survey arXiv:2510.01805, Theorem 2 of Bridson--Kielak--Kudlinska
(arXiv:2307.10725), the section on duality groups in Hughes--Kielak (arXiv:2206.11347), and the remarks on Problem 3.38 of the 2026 problem list
*K3*. The search was not exhaustive.
