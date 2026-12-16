---
rg: 2
id: when-a-normal-subgroup-can-be-hidden
kind: claim
title: A countable group N is safe from the sofic radical in every group in which it is normal iff N has trivial center and all finitely generated groups of automorphisms of N are sofic (given results of Hill and Thom for the center)
distinct_from:
  sofic-radical-soficization: "That defines the radical and shows that it detects nonsoficity. This says which normal subgroups can meet it."
  free-lamp-radical-is-free: "That is an example whose radical is a free group; its rank is infinite, see the proof here. This shows that a free group of finite rank at least 2 never meets the radical of a group in which it is normal."
  solvable-group-with-nonsofic-automorphism-group: "That is an example for the second condition, a finitely generated solvable group that is not safe although its center is trivial."
  hyperbolic-rf-kernel-confines-residual-to-centralizer: "That is about finite quotients of hyperbolic groups. This is about any class of target groups and any ambient group."
---

**Status (2026-12-16).** Written proof. Checked by one AI reviewer; no human expert and no proof assistant has checked it. Item 3 uses Hill's theorem and Thom's preprint, through the pages named in the proof. Items 1 and 2 are elementary; the corollaries use Baumslag's theorem.

For a class `P` of groups let `Rad_P(G)` be the set of all `g in G` that every homomorphism from `G` to a group in `P` kills: the part of `G` that is *hidden* from `P`. For `P` = sofic groups it is trivial exactly when `G` is sofic (`sofic-radical-soficization`). Call a countable group `N` *safe* for `P` if `N ∩ Rad_P(G) = 1` for every countable group `G` that contains `N` as a normal subgroup.

**Theorem.**
1. For every class `P` and every countable group `N` with trivial center: `N` is safe for `P` if and only if `Rad_P(A) = 1` for every countable `A <= Aut(N)`.
2. If `Rad_P(A) = 1` for every countable `A <= Aut(N)`, then `N ∩ Rad_P(G)` lies in the center of `N`, for every countable `G` in which `N` is normal. In fact all of `Rad_P(G)` commutes with `N`.
3. No group with a nontrivial center is safe for sofic groups.

So `N` is safe for sofic groups if and only if its center is trivial and every finitely generated subgroup of `Aut(N)` is sofic.

(For sofic groups the word "countable" can be dropped for `G`; see the proof.)

**Corollaries.** In the first item let `P` contain all finite groups, for example `P` = finite, sofic or hyperlinear groups.
- *Finitely generated residually finite groups.* Let `N` be one, normal in `G`. Then `N ∩ Rad_P(G)` lies in the center of `N`. If the center of `N` is trivial, for example if `N` is free of finite rank at least 2 or the group of a closed surface of negative Euler characteristic, then `N` is safe. If the whole hidden part of a countable group is finitely generated and residually finite, then it is abelian. In particular a finite hidden part is abelian.
- *Extensions.* If `N` is safe for sofic groups and `G/N` is sofic, then `G` is sofic.
- *Contrast, for sofic groups.* Infinite cyclic groups and all finite cyclic groups do occur as hidden parts (Deligne's and Hill's extensions, by Thom's theorem), and so does a free group of infinite rank (`free-lamp-radical-is-free`). A free group of finite rank at least 2 does not.

**What was known.** The embedding `g -> (conjugation by g on N, gN)` for a center-free normal subgroup is standard, and so is Baumslag's theorem that the automorphism group of a finitely generated residually finite group is residually finite. For *split* extensions no condition on the center is needed: G. Arzhantseva and S. R. Gal, *On approximation properties of semidirect products of groups*, https://arxiv.org/abs/1312.7682, treat a finitely generated residually finite kernel with a quotient in a class such as the sofic groups. K. Ersoy, *On minimal non-sofic and omega-non-sofic groups*, https://arxiv.org/abs/2604.19174, Theorem 1.12, shows with the same two ingredients that a finitely generated residually finite maximal normal subgroup of a minimal nonsofic group is central. Searches on 2026-12-16 (this graph and the web; topic words: extension, residually finite, trivial center, sofic, finite residual, automorphism group) found no statement of the equivalence. Only excerpts were read, and no priority is claimed.
