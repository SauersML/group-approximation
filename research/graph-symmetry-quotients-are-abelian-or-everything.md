---
rg: 2
id: graph-symmetry-quotients-are-abelian-or-everything
kind: claim
root: true
title: "For a locally finite graph of infinite rank, every quotient of the pure mapping class group is abelian or contains every countable group"
distinct_from:
  infinite-graphs-finite-type-or-everything: "That page is about the subgroups of these groups; this one is about their quotients, that is, about all homomorphisms out of them."
  big-groups-have-no-maps-to-hyperlinear-groups: "That page treats Sym(N), Homeo of the Cantor set and similar groups, which have no visible quotient at all; here there is one, and it is computed."
---

`X` is a connected locally finite graph of infinite rank (its fundamental group is not finitely generated). `PMap(X)` is its pure mapping class group: proper homotopy equivalences that fix every end, up to proper homotopy (Algom-Kfir and Bestvina, [arXiv:2109.06908](https://arxiv.org/abs/2109.06908)). `PMap_c(X)` is the subgroup of the classes with compact support, and `Q(X)` is its closure. Domat, Hoganson and Kwak ([arXiv:2309.07885](https://arxiv.org/abs/2309.07885), Theorem `thm:semidirectprod` of the source) proved that `Q(X)` is the kernel of the *flux*, which measures how many loops flow from end to end:

    PMap(X) / Q(X) = Z^A,

where `A` has `n - 1` elements if `n >= 1` is the number of ends that are accumulated by loops, and `A` is countably infinite if there are infinitely many such ends (then `Z^A` is the full product).

**Theorem.**

1. Every element of `Q(X)` is a product of four commutators of elements of `Q(X)`.
2. If `N` is a normal subgroup of `Q(X)` and `N` is not `Q(X)`, then `Q(X)/N` contains a copy of every countable group.

No topology is assumed on the quotients.

**Corollary 1.** Let `f` be a homomorphism from `PMap(X)` to any group. Then either `f` factors through the flux, and its image is abelian, or its image contains a copy of every countable group.

**Corollary 2.** The commutator subgroup of `PMap(X)` is `Q(X)`, and `H_1(PMap(X);Z) = Z^A`. In particular `PMap(X)` is perfect if exactly one end is accumulated by loops.

**Corollary 3 (what imitations see).** Let `P` be a property of groups that passes to subgroups and that some countable group does not have. If all countable subgroups of a group `L` have `P`, then every homomorphism `PMap(X) -> L` kills `Q(X)`. Examples for `L`: countable groups; residually finite groups; compact groups; groups of matrices of finite size over a field; left-orderable groups; groups all of whose countable subgroups are sofic, or hyperlinear. So the largest quotient of `PMap(X)` whose countable subgroups are all sofic (or all hyperlinear) is the flux group `Z^A`.

The words "sofic" and "hyperlinear" use that a countable group that is not hyperlinear exists, for example `left-orderable-group-that-is-not-hyperlinear`. Nothing else on this page needs it.

**In plain words.** Take a line that is infinite in both directions, with a loop at every step. You can move all loops one step to the right. Finite things can imitate this flow: one number says how much flows. The theorem says that this is *all* they can see. Whoever looks at the symmetries of an infinite graph through finite glasses sees how many loops flow from which end to which, and nothing else. And whoever sees a little more sees everything: all countable groups.

**Other quotients do exist.** `Q(X)` is not simple. The group `PMap_c(X)` is normal in it and countable, and for every `m >= 2` the elements that act trivially on `H_1(X; Z/m)` form a normal subgroup, which contains the class of the map that sends one loop `b` to `b c^m` for another loop `c`. By the theorem the quotients by these subgroups contain every countable group.

**Surfaces are different.** For every surface of infinite type the closure of the compactly supported mapping classes is *not* perfect: Domat (with an appendix by Dickmann and Domat), *Big pure mapping class groups are never perfect*, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), shows that its abelianization has an uncountable direct sum of copies of the rational numbers as a direct summand. So both parts of the theorem fail for all these surfaces, although the formula for the flux is the same (Aramayona, Patel and Vlamis). In a graph things pass through each other, and so there is enough room to write every symmetry without flow as a product of commutators.

**What was known.** The flux and its kernel, and that `PMap(X)` has first integral cohomology of rank `n - 1`: Domat, Hoganson and Kwak. That `Aut(F)` is perfect for a free group `F` of countable rank: Bryant and Roman'kov, J. Algebra 209 (1998), with the small index property of Bryant and Evans, J. London Math. Soc. 55 (1997); we know the first paper only through Tolstykh, [arXiv:1111.5635](https://arxiv.org/abs/1111.5635). For surfaces with a Cantor set `K` of marked points there is a theorem of the same spirit: if `S` has finite type, every normal subgroup of `Mod(S,K)` contains the kernel of the map to `Mod(S)`, or fixes `K` pointwise (Calegari and Chen, *Normal subgroups of big mapping class groups*, [arXiv:2110.07839](https://arxiv.org/abs/2110.07839)). For homeomorphism groups of some countable compact spaces, uniform perfectness and normal generators: Bhat, Chen, Mamun, Verbanac, Vergo and Vlamis, [arXiv:2412.17103](https://arxiv.org/abs/2412.17103). The proof uses three classical tools: fragmentation, infinite repetition, and the theorem of Schreier, Ulam and Baer on the normal subgroups of `Sym(N)`.

**What we searched** (16 December 2026): this repository, the titles of OpenAI's manuscripts, and the web with the words abelianization, perfect, normal subgroups, quotients, countable quotients, pure mapping class group, infinite graph, closure of compactly supported classes, automorphism group of the free group of infinite rank; full text of arXiv:2309.07885 for "perfect", "abelianization", "quotient". We found no earlier statement of the theorem or of the corollaries.

**Status.** Proved in `graph-symmetry-quotients-are-abelian-or-everything-proof`, and read by one fresh AI agent, no human referee. A guide to this and the neighbouring results: `notes/new-branches/symmetries-of-infinite-graphs.md`.
