---
rg: 2
id: singer-conjecture-for-manifolds-with-a-hierarchy
kind: claim
title: "If a closed aspherical manifold can be cut in finitely many steps into contractible pieces, and its fundamental group is virtually residually torsion-free nilpotent, then its L2-Betti numbers vanish outside the middle dimension; Okun and Schreve proved this up to dimension 4 without the condition on the group; the main step here is due to S. Choi"
distinct_from:
  l2-betti-numbers-when-the-nerve-is-a-manifold: that page computes L2-Betti numbers of reflection groups whose nerve is any closed manifold; this page proves Singer's conjecture for manifolds that can be cut into contractible pieces.
  closed-aspherical-manifolds-have-hopfs-sign: that page is the open question on the sign of the Euler characteristic for all closed aspherical manifolds; this page is a vanishing theorem for a class of them.
---

Cut a closed surface of genus at least 1 along a curve, then along arcs, until only disks are left. Many manifolds of higher dimension can be cut in the same way, step by step, until all pieces are contractible. This page shows that for such manifolds a well-known conjecture on L2-Betti numbers holds in all dimensions, if the fundamental group is of a certain kind.

**The main step is due to Suyoung Choi** (*Singer vanishing and Gal's conjecture*, arXiv:2612.19833, 12 December 2026, Lemma 3.3; not refereed; the paper says that AI was used to develop and check the arguments). It says: if a residually torsion-free nilpotent group acts on a tree without inverting an edge, then the boundary map of the tree stays injective with coefficients in `D ⊗ D`, for every field `F` and with `D` as in Theorem 3 below. From this Theorem 3 follows in a few lines, going up the hierarchy, in the same way as Choi proves it for subgroups of right-angled Artin groups (Theorem 3.5 there). Theorems 1 and 2 then follow with an argument on squares that is in Choi's paper (Proposition 4.4) and in a note of A. Gupta of 14 December. Our part is: the statement for the whole class `𝓗` of groups below, the step for subgroups of finite index, and the case of manifolds with boundary. We found the step for trees later and by another proof, and an earlier version of this page wrongly called it new.

**Setting.** A closed manifold `M` of dimension `n` is *aspherical* if its universal cover is contractible. Singer's conjecture says that then its L2-Betti numbers `b_p^{(2)}(M)` are 0 for `2p ≠ n`. A group is *residually torsion-free nilpotent* if each element `g ≠ 1` survives in some torsion-free nilpotent quotient. A property holds *virtually* if it holds for a subgroup of finite index.

**Groups with a hierarchy.** Let `𝓗_0` contain only the trivial group. Let `𝓗_{r+1}` contain all groups that act on a tree, without inverting an edge, such that every stabilizer of a vertex has a subgroup of finite index in `𝓗_r`. Let `𝓗` be the union of all `𝓗_r`. It contains free groups, free abelian groups of finite rank, right-angled Artin groups on finite graphs, and all subgroups and all extensions of its members.

If `M` is cut along hypersurfaces whose lifts to the universal cover are contractible, `π_1(M)` acts on the tree whose vertices are the pieces of the universal cover and whose edges are the lifts of the hypersurfaces. (If an element exchanges the two sides of a lift, we put a new vertex into the middle of this edge.) So if finitely many such cuts lead to contractible pieces, `π_1(M)` is in `𝓗`.

**Theorem 1.** *Let `M` be a closed aspherical manifold of dimension `n`, and suppose that `π_1(M)` has a subgroup of finite index that is in `𝓗` and residually torsion-free nilpotent. Then `b_p^{(2)}(M) = 0` for `2p ≠ n`.* In particular `(-1)^{n/2} χ(M) ≥ 0` if `n` is even.

**Theorem 2 (with boundary).** *Let `N` be a compact aspherical manifold of dimension `n`, with or without boundary, with a group as in Theorem 1. Then `b_p^{(2)}(N) = 0` for `2p > n`.*

So a group of this kind with `b_p^{(2)} ≠ 0` is not the fundamental group of a compact aspherical manifold of dimension less than `2p`.

**Theorem 3 (algebra).** *Let `F` be any field, and `G` a group in `𝓗` that is residually torsion-free nilpotent. Let `D` be the universal division ring of fractions of the group ring `FG`. Then `Tor_i^{FG}(D, D) = 0` for all `i ≥ 1`, and `D ⊗_{FG} D = D`.*

In words: the group ring sits in its division ring as if one had only inverted some elements, although `D` is in general not flat over `FG`.

**Why it is so.** Theorem 3 goes up the hierarchy. For a group that acts on a tree, the Tor groups are built from those of the stabilizers, and only one new Tor group, in degree 1, can appear at each step. It is 0 because `D` is universal; this is Choi's step. Theorems 1 and 2 follow from Theorem 3 with the argument on squares: over the field with two elements a cohomology class `x ≠ 0` with coefficients in `D` leaves something nonzero on the diagonal, with coefficients in `D ⊗ D` and in degrees at most twice the degree of `x`. By Theorem 3 there is no cohomology with such coefficients below the top degree. So a class below the middle is 0.

**What is known.**

- Okun and Schreve (*The L2-(co)homology of groups with hierarchies*, Algebr. Geom. Topol. 16 (2016), arXiv:1407.1340, Theorem 4.8) proved Singer's conjecture for manifolds with a hierarchy in dimensions at most 4, without a condition on the group. Their starting point was a question of Edmonds for Haken 4-manifolds. For higher dimensions they have a conditional statement. In dimension four Singer's conjecture is now proved for all closed aspherical manifolds (OpenAI, *The Singer conjecture in dimension four*, 25 September 2026). So Theorem 1 goes beyond this only from dimension 5 on.
- S. Choi, in the paper named above, states Theorem 3 for subgroups of right-angled Artin groups, and Theorem 1 for groups that have such a subgroup of finite index, there also for finite complexes with Poincaré duality over the field with two elements. From this the paper derives the conjecture of Gal and a conjecture of Lutz and Nevo. Choi proves Lemma 3.3 with a product of weights along paths in the tree; our proof uses coproducts of division rings. One of us read Choi's Sections 3 and 4 up to Theorem 1.1 by hand and found no gap in Lemma 3.3.
- A. Gupta (Zenodo 10.5281/zenodo.25208164, 14 December 2026, developed with the help of AI systems, not refereed) proved Theorem 3 over the field with two elements for bi-orderable groups that have a finite series with free quotients, and Theorem 1 for subgroups of right-angled Artin groups. We take from there the method and the step for extensions.
- Over subfields of the complex numbers closed under conjugation, a step related to degree 1 is known for amalgams over *finite* groups: *Universal localizations, Atiyah conjectures and graphs of groups* (arXiv:2409.12268).
- Davis and Edmonds (arXiv:1402.7096) showed that for manifolds with a hierarchy the sign of `χ(M)` follows from the inequality of Charney and Davis. So for the sign Theorem 1 adds nothing if that inequality holds, as Choi and Gupta report.
- For fields of odd characteristic the analogue of Theorem 1 is false already for subgroups of right-angled Artin groups (Avramidi, Okun and Schreve, arXiv:2003.01020). Theorem 3 holds there, too; it is the square that needs characteristic 2.
- Without the condition on the group Singer's conjecture is reported to be false in dimension 7 (see [[singer-conjecture-fails-in-dimension-seven]]). The groups there are not residually torsion-free nilpotent, because their group ring over the field with two elements lies in no division ring.

**Limits.** We do not know a closed aspherical manifold that Theorem 1 covers and that is not covered by Gupta's theorem in its most general form; a hierarchy is often easier to see than a series with free quotients. We did not find Theorems 1 to 3 in print for the class `𝓗`; for `𝓗` without the words "of finite index" Theorem 3 follows at once from Choi's Lemma 3.3. Our six searches on 2026-12-16 had missed that preprint, so they do not say much; MathSciNet was not used.

**Open.** Is Theorem 3 true for all residually torsion-free nilpotent groups? Then Theorem 1 would hold without the hierarchy. Can the condition on the group be removed in Theorem 1 if there is a hierarchy?
