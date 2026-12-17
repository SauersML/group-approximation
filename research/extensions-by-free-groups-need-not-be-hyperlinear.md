---
rg: 2
id: extensions-by-free-groups-need-not-be-hyperlinear
kind: claim
title: "Soficity can be lost in an extension by a free group: a locally residually finite group N with an action of the free group F_2 such that N x| F_2 is not hyperlinear"
distinct_from:
  sofic-semidirect-product-closure-fails: "There the acting group has property (T) and the page says that no counterexample with a free acting group is known; here the acting group is free."
  wreath-amalgam-over-the-cube-is-not-hyperlinear: "That is the same way of gluing for an arbitrary Kazhdan group that contains its square; this chooses the Kazhdan group so that the kernel of the map to Z/2 * Z/3 is locally residually finite."
  amenable-quotient-preserves-metric-approximability: "That is the positive theorem for amenable quotients; this shows that it fails for every quotient that contains a nonabelian free group."
  fg-rf-kernel-split-extensions-preserve-soficity: "That is the positive theorem for finitely generated residually finite kernels; here the kernel is only locally residually finite."
artifacts:
  - GroupApproximation/FreeExtension/ShiftGroup.lean
---

A group is *locally residually finite* if each of its finitely generated subgroups is residually finite. Such groups are sofic.

## Statement

**Theorem 1.** There is a finitely generated group `G` with a normal subgroup `N` such that

1. `N` is locally residually finite, so sofic, hyperlinear and MF;
2. `G = N x| Q` with `Q = Z/2 * Z/3`, which is `PSL_2(Z)`;
3. every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix algebras (over a nonprincipal ultrafilter on the natural numbers) is trivial on `N`. So `G` is not hyperlinear, and not sofic. What matrices can see of `G` is exactly `PSL_2(Z)`.

**Corollary 2.** There are a countable locally residually finite group `N` and an action of the free group `F_2` on it such that `N x| F_2` is not hyperlinear. More generally, for every countable group `Q` that contains a nonabelian free group there are a countable locally residually finite group `N` and an action of `Q` on `N` such that `N x| Q` is not hyperlinear.

**In comparison.** If `Q` is amenable, `N x| Q` is sofic for every sofic `N` (Elek and Szabo), and hyperlinear for every hyperlinear `N`. So, for groups `Q` that are amenable or contain a nonabelian free group (for example all linear groups, by the Tits alternative), amenability of `Q` is the same as each of these two permanence properties. Whether this holds for the remaining groups `Q` we do not know. (For a linear group that is not finitely generated, apply the alternative to its finitely generated subgroups.)

**Weak soficity behaves differently.** By a theorem of Glebsky (*Extensions of a residually finite group by a weakly sofic group are weakly sofic*, Rev. Mat. Iberoam. 39 (2023), 1097-1104, Theorem 1.1) a group with a weakly sofic normal subgroup and residually finite quotient is weakly sofic. So `G` and `N x| F_2` are weakly sofic: finite groups imitate them if every bi-invariant distance is allowed. They cannot be imitated with the Hamming distance on permutations or the average distance on matrices. That weakly sofic groups need not be sofic is on main already (`weakly-sofic-not-sofic`).

**MF is lost too.** By `branching-kazhdan-pairs-are-not-mf` every homomorphism from `G` to the unitary group of a norm corona of matrix algebras is trivial on `N` as well. A faithful one on `N x| F_2` would induce a faithful one on `G`, because the index is 6. So `N x| F_2` and the groups `N x| Q` of Corollary 2 are not MF, although `N` is. (For the group of the second proof page no index is needed: there the branching pair lies in `N x| F_2` itself.) In the first part of Corollary 2 the group `N x| F_2` is finitely generated, as a subgroup of finite index in `G`.

**Two extra facts.**

- `N` has no nontrivial homomorphism to `GL_n(K)`, for every `n` and every field `K`. In particular it has no finite quotient except 1. So `N` is not finitely generated, since a finitely generated `N` would be residually finite. This fits `fg-rf-kernel-split-extensions-preserve-soficity`: with a finitely generated residually finite kernel nothing goes wrong.
- `N` cannot be made residually finite in this way (Remark 5 of the proof): if `N` is normal in `G` and residually finite, and `Γ <= N` is finitely generated with `g Γ g^-1 <= Γ` for some `g` in `G`, then `Γ` and `g Γ g^-1` have the same centralizer in `N`. So one-way moves have no effect there. Whether a residually finite group extended by a free group is always sofic stays open here.

## Why, in words

In a finite imitation every Kazhdan subgroup `Γ` has a size (how large are the blocks into which it cuts the space). A conjugate that lies inside `Γ` is at most as large. Here `Γ` contains two conjugates of itself that commute with each other. If one of them were as large as `Γ`, the other would become abelian. So both are really smaller. If the moves that make `Γ` smaller generate an amenable group, one can walk down for a long time and hide the jump back to the top in a small corner. In a free group a small corner does not exist, since most of every finite piece is boundary. The tree of `PSL_2(Z)` has three streets at every crossing. Give each directed edge its own copy of `Γ`, such that walking forward makes it smaller. Compare the two directions of an edge: by symmetry each is at least as large as the other with probability at least 1/2. At a crossing this can be the outgoing one for at most one of the three streets, and `3/2 > 1`.

The kernel `N` contains all these copies of `Γ`, but not the moves. In `N` alone the copies can be given finite sizes, one after the other, and for this only an algebra of the right kind is needed.

## What it rests on

- `branching-kazhdan-pairs-are-not-hyperlinear`, which has a route from `no-rooms-in-matrix-algebras` (proved in Lean).
- Property (T) of `EL_3(R)` for finitely generated associative rings `R`: Ershov and Jaikin-Zapirain, *Property (T) for noncommutative universal lattices*, Invent. Math. 179 (2010), 303-347.
- Bass-Serre theory, in the first proof page only. The rest is elementary.

**The question it belongs to, and what was known.** V. Alekseev and H. Bradford, *Sofic actions, halo products, and metric approximations of groups*, arXiv:2601.18742v1 (26 January 2026), Section 1, page 2, write (a sentence, not a numbered question): "It even remains unknown whether the semidirect product Δ ⋊_β Γ of two sofic groups Γ and Δ is sofic."

- G. Kun and A. Thom, arXiv:2608.06222v3, Theorem A (page 2) with Theorem E (page 3), answered it: `(⊕_(G/Γ) Z/2) x| G` is not sofic for an explicit residually finite group `G` with property (T). So the general question was settled before this page.
- K. Zeng, arXiv:2610.03424v2, Theorem 1.1 (iii) (page 2), gives split extensions that are not hyperlinear, whose kernel is free abelian or free of infinite rank. Again a residually finite group with property (T) acts.
- With a free acting group such simple kernels do not work: every action of a free group on a set is sofic (D. Gao, S. Kunnawalkam Elayavalli and G. Patchell, arXiv:2401.04945, Theorem 2.19), and wreath products of sofic groups over sofic actions are sofic (Theorem A there). So permutational wreath products of a sofic group by a free group are sofic.

What is added here is that the acting group can be free. In the language of Alekseev and Bradford (Definition 4.23 and Theorem 1.1) the action of `F_2` on `N` by automorphisms is not sofic, although all actions of `F_2` on sets are. We found no earlier example with a free acting group, and no source that asks for one. Searched on 16 December 2026: the web, arXiv, DataCite with Zenodo, the Palomar registry, the titles of OpenAI's and Hexagon's results, and Nilradical's list. Not searched: MathSciNet, MathOverflow itself, and Left to Solve. No priority is claimed.

**Two proofs.** `extensions-by-free-groups-need-not-be-hyperlinear-proof` builds `G` as a subgroup of an amalgam. `extensions-by-free-groups-via-moving-coordinates` is simpler and gives the same statements for a quotient of that group: `N` consists of functions on a set with values in one locally finite group, and `Q` only moves the coordinates.

**Status.** One AI agent of the project who had not seen the proof before read it by hand, line by line, and found it correct (see the review of the route). The sentences on MF and the remark that `N` is not finitely generated come from that reader and were checked by the author. The second proof page was read by the agent who found its group, and then by another agent who had no part in it; both found it correct. No human expert has read either proof.

**In Lean.** The first sentence of Corollary 2 is proved in Lean 4 with Mathlib, with nothing assumed beyond Lean's three standard axioms: `exists_extension_by_free_group_not_isHyperlinear` in `GroupApproximation/FreeExtension/ShiftGroup.lean`. It says that there are a countable, locally residually finite, sofic group `N` and an action of `F_2` on it such that `N x| F_2` is finitely generated and not hyperlinear. The proof is that of the second page with `k = F_2`; property (T) of `Γ` and the criterion for branching pairs are proved in Lean as well. An AI agent who did not write it compared the Lean statement with this page. Not in Lean: Theorem 1 (the group `Z/2 * Z/3`, and part 3 on all homomorphisms), the second sentence of Corollary 2 on general groups `Q`, and the sentences on MF.

**Consequence for one-relator groups.** Every one-relator group is sofic if and only if certain groups `R x| F` with `F` free are (`one-relator-soficity-localizes-at-rational-derived-stage`). By Corollary 2 this cannot be done by a general theorem about free acting groups; something about `R` or about the action must be used. J. Son, arXiv:2610.02213v3 (16 October 2026), claims that every one-relator group is sofic. That proof uses no general theorem about free acting groups, so there is no conflict with this page. We did not check it.
