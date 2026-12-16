---
rg: 2
id: micro-supported-amenable-groups-folner-tiles
kind: claim
title: A countable amenable group with a faithful micro-supported action on a Hausdorff space has Følner sets that are tiles
---
**Definitions.** A finite subset T of a group G is a *tile* if G is a disjoint union of left translates cT, c in C. An action of G by homeomorphisms on a nonempty Hausdorff space is *micro-supported* if for every nonempty open set U some nontrivial element of G fixes every point outside U.

**Statement.** Let G be a countable amenable group with a faithful micro-supported action on a nonempty Hausdorff space. Then for every finite subset K of G and every ε > 0 there is a finite tile T of G that contains K and satisfies |Tk \ T| ≤ ε|T| for all k in K.

So G is monotileable in the strong sense of Weiss (2001), who asked whether every countable amenable group is.

**Examples.** The topological full group of a minimal homeomorphism φ of the Cantor set and its derived subgroup: inside every clopen set there are three disjoint clopen sets W, φᵃW, φᵇW, and the permutations of them give a copy of the symmetric group S₃, whose 3-cycles are commutators. For infinite minimal subshifts the derived subgroup is infinite, simple and finitely generated (Matui) and amenable (Juschenko and Monod). Such a group is not residually finite, and not elementary amenable (Chou: a finitely generated infinite simple group never is).

**Compared with** `micro-supported-groups-are-monotileable`: that theorem needs neither amenability nor countability, and gives tiles that contain a given finite set, with no control of their boundary.

**Idea.** Colour each group element by where it puts finitely many points, at a very small scale. Small commuting elements make these colours independent coin flips. By Ornstein and Weiss a stationary coin colouring of an amenable group has an almost equivariant rule that sends each element to a nearby centre. Any rule that reads finitely many colours, applied inside one box, cuts the box into pieces that reassemble to a single exact tile; if the rule is almost equivariant, the tile is almost invariant.

**Literature.** The question for all countable amenable groups is listed as open in arXiv 1705.04091 (2017) and 2308.03270 (2023). We found no earlier statement for topological full groups or for infinite finitely generated simple groups (graph, arXiv listings, Zenodo and five web searches, 2026-12-16).

**Not claimed.** That the tiles can be nested, each a union of translates of the one before.
