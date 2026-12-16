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
- Finitely presented virtually RFRS groups: yes, under the condition named in `virtually-rfrs-pd3-groups-are-3-manifold-groups`.
- Groups that act on `S^2` as convergence groups: yes, `pd3-group-is-hyperbolic-iff-convergence-group-on-s2`.

**What is left in the atoroidal case.** Let `Gamma` have no subgroup `Z^2`. By `pd3-group-is-hyperbolic-iff-convergence-group-on-s2` it is enough to
construct a minimal convergence action on a continuum `B` with `H^i(B; F_2) = 0` for `i` not in `{0, 2}` and with a nonzero fixed class in
`H^2(B; F_2)`. Conversely, a positive answer gives such an action.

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
atoroidal Poincare duality groups of dimension 3 act properly and cocompactly on CAT(0) cube complexes.
