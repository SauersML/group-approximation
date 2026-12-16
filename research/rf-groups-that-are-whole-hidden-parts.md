---
rg: 2
id: rf-groups-that-are-whole-hidden-parts
kind: claim
title: A finitely generated residually finite group is the whole sofic radical of some group iff it is abelian, and then every finitely generated group of its automorphisms can occur as the action (given results of Hill and Thom)
distinct_from:
  when-a-normal-subgroup-can-be-hidden: "That says when a normal subgroup can meet the radical. This says which finitely generated residually finite groups are equal to the radical of a group, and with which action."
  hill-extensions-over-sl6z-are-nonsofic: "That gives finite cyclic radicals, which are central. Here the ambient group may act on the radical, for example by SL(d,Z) on Z^d."
  free-lamp-radical-is-free: "That is a radical that is not finitely generated."
---

**Status (2026-12-16).** Written proof, checked by one AI reviewer; no human expert and no proof assistant has checked it. It uses Hill's theorem and Thom's preprint, through the pages named in the proof, and classical theorems of Baumslag, Gruenberg and Mal'cev on residually finite groups.

`Rad_sof(G)` is the set of elements of `G` that every homomorphism from `G` to a sofic group kills, and `Rad_fin(G)` is the same for finite groups (the finite residual).

**Theorem.**
1. Let `N` be a finitely generated residually finite group. There is a group `G` with `Rad_sof(G) = N` if and only if `N` is abelian. The same holds for `Rad_fin`.
2. Let `A` be a finitely generated abelian group and `Gamma` a finitely generated subgroup of `Aut(A)`. There is a finitely generated group `G` with `Rad_sof(G) = Rad_fin(G) = A` such that `G/A` is residually finite and `G` acts on `A` by conjugation exactly through `Gamma`.

**Example.** For every `d >= 2` there is a finitely generated group `G` whose hidden part is `Z^d`, on which `G` acts as `SL(d,Z)`. So a hidden `Z^d` can be far from central: every nonzero element of it has infinitely many conjugates in `G`, and no nontrivial subgroup of infinite index in it is normal in `G`.

**For finite residuals** the proof uses only the theorems of Deligne and Hill, and not Thom's preprint.

**Earlier work.** Searches on 2026-12-16 (this graph and the web; topic words: finite residual, which groups can occur, finitely generated, residually finite normal subgroup, central extension) found no statement of this. Only excerpts were read, and no priority is claimed.
