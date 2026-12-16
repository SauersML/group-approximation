---
rg: 2
id: every-group-is-monotileable
kind: claim
root: true
title: Every finite subset of every group lies in a finite set whose left translates partition the group
---
**Statement (question of Chou 1980 and Weiss 2001).** Let G be a group and F a finite subset. Then there are a finite set T containing F and a set C of elements of G such that G is the disjoint union of the sets cT, c in C. It is asked whether this holds; we state the positive answer as the claim.

**Status, checked 2026-12-16: open.** MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545), version of May 2026) print it as open. Cecchi Bernales, Molina and Rivas ([arXiv 2611.34879](https://arxiv.org/abs/2611.34879), November 2026) write that no countable group is known to fail even the stronger property of a nested sequence of such tiles.

**Known.** True for residually finite and elementary amenable groups; closed under extensions, directed unions and free products (Chou). True for acylindrically hyperbolic and for one-relator groups (MacManus and Mineh). It is enough to treat finitely generated groups.

**What this graph adds.** `micro-supported-groups-are-monotileable`: true for every group with a faithful micro-supported action on a Hausdorff space, for instance Thompson's groups F, T, V and the infinite simple amenable groups of Juschenko and Monod. In particular every group is a subgroup and a quotient of a monotileable group. So if some group is not monotileable, the property passes neither to subgroups nor to quotients.

`micro-supported-amenable-groups-folner-tiles`: if such a group is countable and amenable, the tiles can be chosen almost invariant (Følner). This is Weiss's stronger form of the question, for this class.

`general-type-hyperbolic-actions-are-monotileable`: true for every group acting on a hyperbolic space with two independent loxodromic elements, if the kernel on the limit set is monotileable. This covers all amalgams A *_C B (C ≠ A, B) in which C contains no nontrivial common normal subgroup, and so the simple lattices of Burger and Mozes in products of two trees.

## Attempts

1. **Tiles that move freely.** Look for a finite set T, with at least two elements, such that a single uncovered point can be moved to any other place by exchanging finitely many disjoint translates of T; then only a count modulo |T| would be left. *Impossible in every group.* Such exchanges put 1 − a into the left ideal ℚ[G]T for every a in G, where T also denotes the sum of its elements. As the coefficients of T have sum |T| ≠ 0, the ideal is all of ℚ[G]. Group rings in characteristic 0 are directly finite (Kaplansky), so T is a unit. If 1_C · T is the constant function 1, then 1_C is the constant 1/|T|, which is not an indicator function. So a set that moves freely never tiles.
2. **Tiles that move freely only inside a finite box of commuting elements.** Works when conjugates of small elements commute: `micro-supported-groups-are-monotileable`.
3. **The same box, cut by a rule taken from ergodic theory.** Any rule that reads finitely many independent colours of a group element cuts the box into the pieces of one exact tile. An almost equivariant rule gives an almost invariant tile: `micro-supported-amenable-groups-folner-tiles`.

4. **Two long loxodromics that every element of the finite set turns away.** Works for actions on hyperbolic spaces that are topologically free on the limit set; when they are not, attempt 2 applies. Together: `general-type-hyperbolic-actions-are-monotileable`.
5. **Only the dynamics on a boundary, no metric.** `ping-pong-tile-lemma` gives a tile from any ping-pong configuration, also with more than two players. With two players it covers every extremely proximal minimal action: `extreme-boundary-actions-are-monotileable`.

*Not covered:* finitely generated infinite groups that have neither small supports nor two independent loxodromics on any hyperbolic space, and are not residually finite. Tarski monsters are of this kind: they are torsion groups, so they contain no loxodromics, and commuting elements lie in one cyclic subgroup. The free Burnside groups of large exponent are also open here, and so are lattices on exotic buildings of higher rank that are not known to be residually finite. (Cocompact lattices on symmetric spaces of noncompact type are covered: modulo a finite kernel they are finitely generated linear groups, hence residually finite.)

*What would revive it:* for torsion groups that are limits of hyperbolic groups, a tile F ∪ {z_1, z_2} chosen at one scale so that it survives all later quotients.
