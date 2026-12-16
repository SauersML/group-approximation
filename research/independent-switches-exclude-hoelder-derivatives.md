---
rg: 2
id: independent-switches-exclude-hoelder-derivatives
kind: claim
title: "Let n pairs of diffeomorphisms of the interval or the circle have the same central commutator c, such that each z_i commutes with the other z_j and x_j; if the derivatives satisfy a Hölder condition with exponent larger than 1/n, then c is the identity; so no hotel with three rooms acts by such maps with c nontrivial"
distinct_from:
  row-hotels-with-commuting-switches-are-not-smooth: "That is about C^1 maps, where only continuity of the derivative is known, and needs a special hotel. This is about Hölder derivatives and needs only three rooms."
  smooth-hotels-copy-only-neutral-elements: "That gives conditions for C^1 actions of hotels. This excludes the smoother actions."
---

**In words.** A switch is a pair of maps `z, x` with a commutator `c` that commutes with everything. One switch can live among C^1 maps of an interval, but not among C^2 maps; this is classical. With `n` switches that do not disturb each other the border comes closer to C^1: the derivatives cannot satisfy a Hölder condition with an exponent above `1/n`. A hotel with three rooms contains any number of switches of this kind. So it cannot act, with `c` nontrivial, by C^1 maps whose derivative satisfies any Hölder condition at all.

## The theorem

Let `0 < a <= 1`. An orientation-preserving C^1 diffeomorphism of `[0,1]`, or of the circle, is *of class C^(1+a)* if there is a constant `C` such that `|g'(y) - g'(z)| <= C |y - z|^a` for all points `y, z`; on the circle `|y - z|` is the distance along the circle. These maps form a group. C^2 maps are of class C^(1+a) for every such `a`.

**Theorem G (independent switches and Hölder derivatives).** Let `n >= 1`, and let `z_1, ..., z_n, x_1, ..., x_n` be orientation-preserving diffeomorphisms of `[0,1]`, or of the circle, of class C^(1+a). Let `c` be an orientation-preserving C^1 diffeomorphism that commutes with all of them, such that

    z_i commutes with z_j for all i, j,      z_i commutes with x_j for i != j,      z_i x_i = c x_i z_i.

(Nothing is assumed about `x_i` and `x_j`.) If `a > 1/n`, then `c = 1`.

**Corollary (hotels).** Let `G` satisfy (H1), (H2) and (H3) of `nonhyperlinear-by-copies-of-a-perfect-group`, with at least three rooms (here the set of rooms may be finite). Let `0 < a <= 1`. Then every homomorphism from `G` to the group of orientation-preserving diffeomorphisms of class C^(1+a) of `[0,1]`, or of the circle, sends `c` to 1.

## Remarks

1. *C^2 is classical.* `z_o` and `x` generate a nilpotent group, because their commutator `c` is central. Plante and Thurston showed that nilpotent groups of C^2 diffeomorphisms of `[0,1]` are commutative. So `c = 1` in every C^2 action on `[0,1]` of a group with (H1) and (H2). No rooms are needed for this.
2. *Commuting switches, and why `1/n` is right.* If the `x_i` commute with each other too, the maps generate a quotient of the Heisenberg group of dimension `2n+1`. For these groups Escayola and Rivas (arXiv:2305.00342v3, Theorem B) found the exact bound: on `[0,1]` there are faithful actions of class C^(1+a) for `a < 1/n`, and none for `a > 1/n`. So the number `1/n` in Theorem G cannot be made smaller. If `c != 1`, the action of the Heisenberg group is faithful: `c` has infinite order, and every nontrivial normal subgroup of this group contains a nontrivial power of `c`. So for the example with eight generators (`locally-indicable-not-hyperlinear-from-a-free-group-proof`), where the conjugates of `x` commute, the corollary for `[0,1]` follows from their theorem. Theorem G says that the bound does not depend on the relations between the `x_i`.
3. *C^1 is different.* Every finitely generated torsion-free nilpotent group, so every Heisenberg group, acts faithfully on `[0,1]` by C^1 maps (Farb and Franks). So the conclusion of Theorem G is false for C^1 maps. For the corollary this decides nothing.

**Credit and novelty.** The method is that of Deroin, Kleptsyn and Navas, *Sur la dynamique unidimensionnelle en régularité intermédiaire*, Acta Math. 199 (2007), who prove such a lemma for commuting maps; a version that is close to ours is quoted as Theorem 4.2 and Lemma 4.3 in arXiv:2305.00342v3. For Heisenberg groups the bound `1/n` is due to Escayola and Rivas, and arXiv:2603.28185 (Escayola and Kleptsyn) treats all finitely generated torsion-free nilpotent groups. What we have not found in print is the case in which the `x_i` satisfy no relations with each other. The searches of 2026-12-16 had the topic words nilpotent groups of interval diffeomorphisms, critical regularity, Heisenberg groups, generalized Kopell lemma. The author had the bound `2/n`, for even `n`; the bound `1/n` and the idea of its proof are due to the first reader, ga-cite-exist-ref-48.

**Status.** Proved by hand in `independent-switches-exclude-hoelder-derivatives-proof`. Read line by line by an AI agent who had seen neither the statement nor the earlier version (review file). No human expert has read it, and it is not formalized.
