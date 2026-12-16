---
rg: 2
id: groups-with-only-cyclic-subgroups-can-be-tiled
kind: claim
title: Some infinite groups in which every proper subgroup is cyclic are monotileable, both without torsion and with all proper subgroups of prime order
---
![Two copies of one long relator can agree only along a few blocks](../notes/tiles/barcode-relator.svg)

**In plain words.** A group is *monotileable* if every finite set F in it lies in a finite set T such that the group is a disjoint union of left translates cT. It is not known whether every group has this property (Chou, Weiss). Here it is proved for some infinite groups in which all proper subgroups are cyclic. The groups below have no nontrivial finite quotients to work with and no smaller pieces, and those of the second kind have no element of infinite order. So the older methods that we know stop there.

**Statement.** Let G_0 be a torsion-free hyperbolic group that is not cyclic, for example a free group of rank two.

1. G_0 has a quotient G that is torsion-free, not cyclic, in which every proper subgroup is cyclic, and which is monotileable.
2. G_0 has an infinite quotient G in which every proper subgroup is trivial or has prime order, and which is monotileable. There are continuum many such quotients, pairwise not isomorphic.

Groups with these properties, without the tiles, were first constructed by Ol'shanskii (torsion-free: 1979; subgroups of prime order: 1980).

**The tool.** Let H be a hyperbolic group that is not virtually cyclic and in which every virtually cyclic subgroup is cyclic, infinite or of odd order. Let r be an element of infinite order that is not a proper power, whose translation length T is much larger than the overlap Λ ≥ 1 of any two different translates of its axis. Then the quotient of H by the normal closure of r lifts back to H by a random section with error at most CΛ/T, where C does not depend on r as long as r is given by a uniformly quasi-geodesic periodic path. Take a tile of H that can be peeled off finite sets, with a fixed proportion of free elements at each time. If CΛ/T is below a bound that depends on the tile, it stays a tile in the quotient (`peelable-tiles-survive-random-sections`). For powers r = xⁿ there is a statement of the same kind, with a constant that depends on x: `long-power-quotients-have-random-sections`.

**Idea.** Let K be a subgroup of H that is not virtually cyclic, and a a generator of H. To force a into K one kills a long word

r = a · vu^{n_1} · vu^{n_2} ⋯ vu^{n_N}, u and v in K, n_i = (N + i)c_0.

The lengths of the blocks are all different. So two consecutive blocks tell the place in the word, as the widths of the bars in a barcode do, and two different copies of the word can agree only along a few blocks (picture). There are N blocks, each of length about N. So overlap divided by length is about 1/N, as small as we want. One treats all pairs of elements and all generators, one after the other. Each new word is chosen after the tiles for the earlier groups, and so long that all later errors together do not disturb them. Killing prime powers in between makes the group a torsion group.

**What stays open.**

- *Every* group of this kind. The words here are chosen very long, depending on the tiles. For a given group whose relators are not chosen in this way nothing is proved. (We do not continue this.)
- Tarski monsters in the narrow sense, where all proper subgroups have the same prime order p. In part 2 the primes grow. With a fixed p the errors of the random sections do not become small, and this method stops. Another argument gives monotileable ones for every large p: `some-tarski-monsters-are-monotileable`.
- Torsion groups in general, and the general question `every-group-is-monotileable`. (We do not continue this.)

**Literature.** The groups are not new, only the tiles are. A. Yu. Ol'shanskii, *Infinite groups with cyclic subgroups*, Dokl. Akad. Nauk SSSR 245 (1979), *An infinite simple torsion-free Noetherian group*, Izv. Akad. Nauk SSSR 43 (1979), and *An infinite group with subgroups of prime orders*, Izv. Akad. Nauk SSSR 44 (1980). That every G_0 as above has a torsion-free quotient in which all proper subgroups are cyclic is due to Ol'shanskii, *On residualing homomorphisms and G-subgroups of hyperbolic groups* (1993), Corollary 1. The scheme of adding one long relator for each generator and each subgroup with two generators is in that paper and in Ol'shanskii, Osin and Sapir, *Lacunary hyperbolic groups* ([arXiv math/0701365](https://arxiv.org/abs/math/0701365)); their relators are of a similar form. Torsion-free examples as limits of hyperbolic groups are also in Coulon, Fournier-Facio and Ho ([arXiv 2508.21244](https://arxiv.org/abs/2508.21244)). The proof here uses the small cancellation theorem of Coulon ([arXiv 1302.6933](https://arxiv.org/abs/1302.6933), Section 3) and the exact projections of Bestvina, Bromberg, Fujiwara and Sisto ([arXiv 1711.08722](https://arxiv.org/abs/1711.08722)). We found no earlier statement on tiles in such groups (our graph and a few web searches on 2026-12-16; a short search only).
