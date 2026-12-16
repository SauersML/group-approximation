---
rg: 2
id: virtually-rfrs-pd3-groups-are-3-manifold-groups
kind: claim
title: Every virtually RFRS Poincare duality group of dimension 3 is the fundamental group of a closed aspherical 3-manifold
---

Let `G` be a Poincare duality group of dimension 3 over `Z` with a finite-index subgroup that is RFRS (residually
finite rationally solvable), for example a virtually special one. Then `G` is the fundamental group of a closed aspherical
3-manifold, and this manifold is virtually fibred over the circle.

`G` is not assumed to be finitely presented; it follows that it is. So Wall's question (`every-pd3-group-is-a-3-manifold-group`) has the answer yes for all virtually RFRS groups.

**What changed on 2026-12-16.** The first version of this page assumed that `G` is finitely presented, and it used the vanishing of the first L2-Betti number from hexagon:2611.01043, a preprint written by AI systems that is not refereed
and builds on OpenAI's *The Singer conjecture in dimension four*. Neither is needed now. The new proof goes through finiteness of subgroups: by
`pd3-groups-in-division-rings-are-almost-coherent` every finitely generated subgroup of an RFRS Poincare duality group of dimension 3 is of type `FP`. By a theorem on coherent RFRS groups (arXiv:2603.16763, Theorem 3.5) the second L2-Betti number is then 0, and by duality the first is 0 too. Then Kielak's
fibring theorem applies. A second, independent route to the vanishing is `pdn-groups-have-zero-first-l2-betti-number`. It covers all duality groups of dimension at least 3 and rests on OpenAI's proof. There is also an independent second route to the vanishing: `pdn-groups-have-zero-first-l2-betti-number`, for all duality groups of dimension at least 3, which rests on OpenAI's proof.

**Other cases that were known before, by other methods.**
- *Hyperbolic groups:* `torsion-free-cannon-conjecture-holds` and Bestvina--Mess.
- *Groups without `Z^2` that act properly and cocompactly on a CAT(0) space*, and groups with a finite-index subgroup of
  this kind. They are hyperbolic by M. Kapovich and B. Kleiner, *The weak hyperbolization conjecture for 3-dimensional CAT(0) groups*, Groups Geom. Dyn. 1
  (2007), Theorem 2.
- *Virtually compact special groups, with or without `Z^2`:* `virtually-special-pd3-groups-are-3-manifold-groups`, whose proof uses no L2-Betti numbers.

**Status.** Proof in `virtually-rfrs-pd3-groups-are-3-manifold-groups-proof`. Three AI readers found no error in the argument, and one of them checked the final text. They read the quoted theorem on coherent RFRS groups with its proof, but not the theorem of Okun and Schreve on which that proof rests. No human expert has read it, and there is no Lean proof. We did not find the statement
elsewhere. We looked on 2026-12-16 in S. P. Fisher, G. Italiano, D. Kielak, *Virtual fibring of Poincare-duality groups* (arXiv:2506.14666), whose Theorem 5.8 gives the result when the first L2-Betti number is 0; in Section 4 of Kielak's survey arXiv:2510.01805; in Theorem 2 of
Bridson--Kielak--Kudlinska (arXiv:2307.10725); in the section on duality groups in Hughes--Kielak (arXiv:2206.11347); in arXiv:2603.16763; and in the remarks on Problem 3.38 of the 2026 problem list *K3*. The search was not exhaustive.
