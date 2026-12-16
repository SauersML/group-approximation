---
rg: 2
id: torsion-limits-of-hyperbolic-groups-can-be-tiled
kind: claim
title: Some infinite torsion groups without finite quotients, made as limits of hyperbolic groups, are monotileable
---
![The tile, a free element, and a long relator loop with its cut](../notes/tiles/torsion-tile.svg)

**In short.** Every finite set in these groups lies in a finite shape whose copies fill the group exactly once. Known constructions of such shapes start from a finite quotient, from smaller groups that are already understood, or from an element of infinite order; none of these is available here. A fourth way uses elements with small supports. It works for some simple torsion groups (`simple-torsion-groups-with-folner-tiles`), so the groups below are not the first torsion groups of this kind; whether it applies to them we do not know. The method here is a different one: a finite set is peeled, one element at a time (picture 2), and the tile comes from a hyperbolic group of which the torsion group is a quotient (picture 3).

**Definition.** A group G is *monotileable* if every finite subset lies in a finite set T such that G is a disjoint union of left translates cT.

**Statement.** Let G_0 be a hyperbolic group that is not virtually cyclic and has no nontrivial finite normal subgroup, for instance a free group of rank two. Then G_0 has an infinite quotient G such that

1. every element of G has finite order;
2. G has no finite quotient except the trivial one;
3. G is monotileable.

G is the direct limit of hyperbolic groups G_0 → G_1 → G_2 → …, where G_{j+1} is G_j itself or is obtained from G_j by killing one power xⁿ of an element x of infinite order that generates a normal subgroup of the maximal virtually cyclic subgroup E(x). The proof shows more: 3 holds for every such sequence in which the exponents n are chosen large enough, one after the other, each depending on the groups before it and on x. Without the condition on x the next group can be finite, however large n is: in G_0 = (A_5 × ⟨c⟩) *_{A_5} A_6 let x = kc with an involution k in A_5; then for every odd n killing xⁿ leaves only ℤ/n (example of a referee).

**Why it is not covered by earlier results.** An infinite finitely generated group with 1 and 2 is not residually finite, it is not elementary amenable (Chou: finitely generated elementary amenable torsion groups are finite), and it has no element of infinite order. So finite quotients, loxodromic elements and the ping-pong lemma do not apply (`ping-pong-tiles-exclude-torsion-and-amenability`). Extensions and unions do not help either: every nontrivial quotient of G is again an infinite finitely generated group with 1 and 2, and a finitely generated directed union is equal to one of its members. We do not know whether G has a faithful micro-supported action; if it had one, 3 would also follow from `micro-supported-groups-are-monotileable`.

**What it does not say.** Nothing about groups of bounded exponent: the group G of the proof contains elements of arbitrarily large order. Nothing about Tarski monsters: only powers are killed, and no relation is added that makes two elements generate everything. The general question `every-group-is-monotileable` stays open.

**Idea.** Let H be a hyperbolic group that is not virtually cyclic and has no nontrivial finite normal subgroup. Every finite set in H completes to a tile T that can be peeled off finite sets, with a fixed proportion of free elements at each time (`hyperbolic-groups-have-peelable-tiles`). When a very long power is killed, the quotient lifts back to H by a random section with few errors (`long-power-quotients-have-random-sections`). So finite sets in the quotient still have free elements, and T is still a tile (`peelable-tiles-survive-random-sections`). Errors add up along the sequence, and they can be made summable.

**Literature.** Infinite torsion quotients of hyperbolic groups are due to Gromov and Ol'shanskii. Known monotileable groups: residually finite groups, elementary amenable groups and free products (Chou), hyperbolic groups (Akhmedov, [arXiv 2309.02607](https://arxiv.org/abs/2309.02607)), acylindrically hyperbolic groups (MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). Gao, Jackson and Seward studied the stronger ccc property ([arXiv 1201.0513](https://arxiv.org/abs/1201.0513)); in the list of ccc groups that Seward quotes ([arXiv 1104.1231](https://arxiv.org/abs/1104.1231)) torsion groups occur only through locally finite or residually finite groups and the like. We found no earlier statement on tiles in limits of hyperbolic groups (our graph, arXiv listings, Zenodo and five web searches, 2026-12-16; a short search only, and we did not see the paper of Akhmedov and Fulghesu itself).
