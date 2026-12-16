---
rg: 2
id: every-large-power-keeps-cubulated-groups-cubulated
kind: claim
title: If h generates its own maximal elementary subgroup and no power of h fixes a wall, then adding h^m = 1 keeps a cubulated hyperbolic group cubulated for every large m, also when the group has torsion
---

**Which `h` are allowed.** `K` is a hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex `X`. `K` may have torsion. `h` is an element of infinite order with two properties:
- (E) `E(h) = ⟨h⟩`. Here `E(h)` is the maximal virtually cyclic subgroup that contains `h`. So `h` is not a proper power, nothing of finite order commutes with a power of `h`, and nothing turns `h` around.
- (W) No power `h^j`, `j ≠ 0`, maps a hyperplane of `X` to itself.

**Theorem.** There is `m_0` such that for every `m ≥ m_0` the group `K/⟨⟨h^m⟩⟩` is hyperbolic and acts properly and cocompactly on a CAT(0) cube complex.

By Agol's theorem the quotient is then virtually special, so residually finite and linear over the integers.

**Why torsion does no harm.** Let `R` be the normal closure of `h^m`. For large `m` it acts freely on the vertices of `X`. We subdivide `X` first, so the centres of the old cubes are vertices too. So `R\X` is a cube complex without singular points, and `K/R` acts on it, with torsion or not. All walls are built on `R\X`. No torsion-free subgroup of finite index is needed.

**Why "every large `m`" matters.** For multiples `m` of some unknown number the result is known, for every `h`: this is the malnormal special quotient theorem of Wise (Agol, Groves and Manning, arXiv:1405.0726). But suppose that `K` has a finite quotient in which `h` has order `o`, and that we want to destroy this quotient by the relation. Then `o` must not divide `m`, while the unknown number may be a multiple of `o`. This is needed to make a group simple by relations `h^m = 1`.

**The idea.** Take the axis `ℓ` of `h`. After adding `h^m = 1` it closes up to a circle with `mτ` edges. Glue each hyperplane that crosses the circle to the hyperplane at the opposite point, and do this for all translates of the circle, again and again. The result is a class of hyperplanes. Every path that closes up in `R\X` crosses the class an even number of times, because on each circle the crossings come in opposite pairs. So each class cuts the vertices of `R\X` into two halves. This works for every `m` for which `mτ` is even, without any smallness. What needs large `m` is that these walls are thin and separate well. For this we use the space of Delzant, Gromov and Coulon, in which the circles are filled by hyperbolic discs.

**The smallest case.** `X` a tree and all stabilizers finite, for example `K` a free product of finite groups. For free products of finite groups the theorem is not new: for `h` with (E) and large `m` the relation `h^m` satisfies the small cancellation condition `C'(1/6)` over the free product, and Martin and Steenbock (arXiv:1409.3678) cubulate all such quotients. In a tree (W) says nothing, a hyperplane is the midpoint of an edge, and a wall jumps from an edge to the opposite edges on all circles through it. The proof is written for all `X`; at the only place where a tree is easier (Lemma 2) we say so.

**The question behind it.** Agol (ICM 2014, Problem 14) and Wise (ICM 2014, Problem 13.16) asked: let `G` be hyperbolic and virtually special, with an almost malnormal family of quasiconvex subgroups `P_i`. Is `G/⟨⟨N_1, ..., N_n⟩⟩` virtually special for all normal subgroups `N_i` of finite index in `P_i` that avoid a fixed finite set of nontrivial elements? Lubotzky, Manning and Wilton (arXiv:1702.08200) showed that the answer is no in general. In their examples the `P_i` are free groups of rank at least 17. (E) says exactly that `⟨h⟩` is almost malnormal, and the `N` are then the groups `⟨h^m⟩`; they avoid a given finite set for all large `m`. The theorem here says that the answer is yes for one infinite cyclic subgroup `P = ⟨h⟩` with (W). What is special about `⟨h⟩` is that a circle has opposite points; this gives the walls. For free groups `P` of large rank such walls need not exist, by the examples of Lubotzky, Manning and Wilton.

**What else was known.** For fillings with all `N_i` inside certain subgroups of finite index see also Groves and Manning (arXiv:2008.13677) and Einstein and Groves (arXiv:2010.14441); as far as we can see from excerpts, for `P = ⟨h⟩` this again gives only multiples of some number. Futer and Wise (arXiv:2106.04497) prove a criterion for quotients of torsion-free cubulated hyperbolic groups; for large powers of an `h` as above it should apply if `K` is torsion-free and acts freely (we did not check its hypotheses). They list cubulated hyperbolic groups with torsion as an open problem, for random quotients, and name two ways: to develop the theory with torsion, or to use hyperbolic Dehn filling and to apply the criterion to the universal cover. The proof here is close to the second way, for powers of one element, but builds the walls by a parity count and does not use their criterion. One-relator products `A * B/⟨⟨w^n⟩⟩` with `n ≥ 4` and locally indicable factors: arXiv:1812.09588. Searched on 2026-12-16, by topic, in about ten short searches. We found no page with the theorem. We did not go through all papers that cite arXiv:1702.08200. This is not a priority claim.

**Meant for.** Infinite simple torsion groups with a prescribed first L2-Betti number (in work).

Route: `every-large-power-keeps-cubulated-groups-cubulated-proof`.
