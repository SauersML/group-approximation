---
rg: 2
id: surface-has-finite-type-iff-its-groups-are-sofic
kind: claim
title: "A surface has finite type exactly if all countable groups of its mapping classes are sofic"
distinct_from:
  big-mapping-class-groups-contain-ordered-groups: "That says which groups embed; this draws the consequence for sofic and hyperlinear groups and shows which parts of a big mapping class group are sofic."
  left-orderable-group-that-is-not-hyperlinear: "That is one countable group; this is a statement on all surfaces."
---

Conventions: surfaces are connected and oriented, with empty boundary or finitely many boundary circles, which all maps and isotopies fix pointwise; all maps preserve the orientation. `Map(S)` is the mapping class group and `PMap(S)` the subgroup that fixes every end. `Map_f(S)` is the subgroup of the classes that have a representative with support in a subsurface of finite type. It contains all classes with compact support, and also those that braid finitely many punctures (isolated planar ends).

**Theorem 1.** For a surface `S` the following are equivalent:

1. `S` has finite type (its fundamental group is finitely generated);
2. every countable subgroup of `Map(S)` is sofic;
3. every countable subgroup of `Map(S)` is hyperlinear.

If `S` has infinite type, then `Map(S)` contains even a finitely generated simple left-orderable group that is not hyperlinear. If `S` has infinite genus, it can be chosen in the closure of the classes with compact support; for finite genus this is impossible.

*MF groups.* The same holds with "MF" in the place of "sofic": countable residually finite groups are MF, and there is a countable left-orderable group that is not MF (`left-orderable-group-that-is-not-mf`). (Added after the readings.)

**Theorem 2 (where the border runs).** Let `S` be a surface and `G` a countable subgroup of `Map(S)`.

1. *Finite support.* Let `G_f = G n Map_f(S)`, and call `G/G_f` the image of `G` *at infinity*. If this image is trivial, amenable or free, or if it has a free normal subgroup with amenable quotient, then `G` is sofic. If it is free, every finitely generated subgroup of `G` is even a limit of residually finite groups (in the space of marked groups). For the last case this stronger statement is false in general: if `S` has infinite type, the Baumslag-Solitar group `BS(2,3)` is a subgroup of `Map(S)` with `G_f` trivial, since it is left-orderable; it has a free normal subgroup with amenable quotient, but it is finitely presented and not residually finite.
2. *Homology.* If `G` acts on `H_1(S;Z)` through an amenable group, then `G` is sofic. In particular all countable subgroups of the Torelli group are sofic, also if their elements have no compact support.
3. *Fixed ends.* All countable subgroups of `PMap(S)` are sofic if and only if `S` has finite genus; the same holds with "hyperlinear".

**In words.** Matrices and permutations can imitate everything that happens in a bounded part of a surface, and everything that homology does not see. They can fail when infinitely many handles or ends are shuffled at the same time. One shift of handles is not enough for this, and neither are several shifts, as long as there are no relations between them at infinity.

**The switch behind the boundary.** In the group of `left-orderable-group-that-is-not-hyperlinear` a central element `c` of infinite order is a commutator, `z_o x = c x z_o`. In a surface with a boundary circle one may think of the twist `t` along this circle, which is central. It cannot play this role:

**Remark.** Let `t` be the twist along a boundary circle of `S`, and suppose that `t` is not trivial (so `S` is not a disc or a disc minus one point). If `x, z in Map(S)` and `x z x^-1 = t^n z`, then `n = 0`.

So in `Map(S)` the element `c` has to be something else; in the embedding of `big-mapping-class-groups-contain-ordered-groups-proof` it moves every one of the infinitely many handles (or ends) that are used.

**What was known.** `Map(S)` is residually finite if and only if `S` has finite type, and `PMap(S)` if and only if `S` has finite genus: Patel and Vlamis, [arXiv:1703.02665v2](https://arxiv.org/abs/1703.02665v2), Theorem 3. If `S` has infinite genus, no planar ends and a self-similar space of ends, every countable group is the isometry group of a hyperbolic metric on `S`, and so a subgroup of `Map(S)`: Aougab, Patel and Vlamis, [arXiv:2007.01982v2](https://arxiv.org/abs/2007.01982v2), Theorem 6.2; for these Theorem 1 follows from any group that is not hyperlinear. For the plane minus a Cantor set it follows from Theorem 5.1 of Calegari and Chen ([arXiv:1907.07903v4](https://arxiv.org/abs/1907.07903v4)) and a left-orderable group that is not hyperlinear. We found no earlier statement on sofic subgroups of mapping class groups of surfaces of infinite type (searched on 16 December 2026, partly through search excerpts only).

**Status.** Theorem 1 and part 3 of Theorem 2 use `left-orderable-group-that-is-not-hyperlinear`; the other parts do not. Proved in `surface-has-finite-type-iff-its-groups-are-sofic-proof`. The first draft was read by one fresh AI agent of the project, who found one false sentence (corrected) and proved the case of a free image, which the draft had listed as open. The present text was read by a second one. No human expert has read it.

**What stays open.** Is `G` sofic if its image at infinity is residually finite? In our example that is not hyperlinear, `G_f` is trivial, so the image at infinity is `G` itself.
