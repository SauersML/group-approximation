---
rg: 2
id: below-lamp-groups-the-radical-has-no-finite-classes
kind: claim
title: If a group can be imitated by a lamp group with sofic parts, then every element other than 1 of its sofic radical has infinitely many conjugates
distinct_from:
  lamp-groups-are-not-below-groups-with-central-radical: that says that lamp groups are not below groups with central radical; this gives the other direction, for all generalized wreath products of sofic groups.
  imitation-order-carries-the-sofic-radical: that transfers laws of the radical; here all laws may agree, and the obstruction is how the group moves its radical.
  central-extensions-sofic-iff-virtually-split: that says which central extensions are sofic; this says that the ones that are not sofic cannot be imitated by lamp groups.
---

Notation as in `imitation-order-carries-the-sofic-radical`. For a group `Q` that acts on a countable set `X`, and a group `A`, let `A wr_X Q` be the group of finitely supported functions `X -> A`, extended by `Q`.

**Theorem.** Let `A` and `Q` be sofic groups and let `Q` act on a countable set `X`. Let `G` be a group with `G <= A wr_X Q`. Then every element `r != 1` of the sofic radical `Rad(G)` has infinitely many conjugates in `G`.

So `G` is not below any such lamp group if `Rad(G)` contains a finite normal subgroup other than `1` of `G`, or a central element other than `1`.

**Theorem 2 (closure).** Let `C` be the class of all groups `H` with this property: for every countable group `G`, all maps `phi_k : G -> H wr Sym(n_k)`, `k = 1, 2, ...`, with defect tending to `0` on all pairs, and every `r` in `Rad(G)` with finitely many conjugates in `G`, `d(phi_k(r), 1) -> 0`. Then:
1. sofic groups are in `C`, and if `A` and `Q` are in `C` and `Q` acts on a countable set `X`, then `A wr_X Q` is in `C`;
2. if `K <= H` and `H` is in `C`, then `K` is in `C`;
3. if `G <= H` and `H` is in `C`, then every element other than `1` of `Rad(G)` has infinitely many conjugates in `G`.

So the Theorem holds for all groups obtained from sofic groups by finitely many steps `A wr_X Q`, and for everything below them. We do not know whether `C` is closed under unions of ascending chains. (Theorem 2 was found by the referee `ga-inclusions-ref-8` and read by an independent second referee.)

**Corollary** (given the theorems of Kun and Thom). Let `W_A` be a lamp group as in `lamp-degrees-are-ordered-by-divisibility`, with a nontrivial countable abelian group `A`, and let `E` be a central extension of a sofic group that is not sofic. Then neither of `W_A` and `E` is below the other. For example, given Thom's preprint (see `symplectic-covers-are-ordered-by-divisibility`), no `W_A` can be compared with an `m`-fold cover of `Sp(2g,Z)`, for `g >= 5` and `m >= 3`.

**Consequence for `nonsofic-group-strictly-below-binary-lamps`.** A nonsofic group whose sofic radical is finite or central is not below `W_(Z/2)`. So the 4-fold cover of `Sp(2g,Z)`, which was a candidate, is out.

**Meaning.** A lamp configuration lights finitely many lamps. If `r` has only finitely many conjugates, then a subgroup of finite index permutes the sets of lamps that `r` lights at the points of a model. These sets are finite, so together they are a finite model, and in it `r` can be seen with labels in `A` alone. As `A` is sofic, `r` was not in the radical.

**What is known.** A positive result: `A wr_X Q` is sofic if `A`, `Q` and the action are sofic. This is due to Gao, Kunnawalkam Elayavalli and Patchell, https://arxiv.org/abs/2401.04945; see also Alekseev and Bradford, https://arxiv.org/abs/2601.18742. We found no statement about groups that such a wreath product can imitate when the action is not sofic (three web searches, listed in part in the review, and a search of this repository, 2026-12-16). This is not a claim of priority.
