---
rg: 2
id: left-orderable-group-that-is-not-hyperlinear
kind: claim
title: "There is a countable group of homeomorphisms of the line that is not hyperlinear"
distinct_from:
  left-orderable-non-sofic-group: "That is the root question for sofic groups; this is the stronger statement for hyperlinear groups, with an explicit group."
  infinite-left-orderable-kazhdan-group: "That is an open question on property (T); the group here is not built from Kazhdan groups."
---

**Theorem.** There is a countable left-orderable group that is not hyperlinear. In particular it is not sofic.

**In plain words.** A countable group is left-orderable exactly if it acts faithfully on the real line by homeomorphisms that never turn the line around. If an element of such a group moves a point, then repeating this element never brings the point back; so there is no torsion. And still this group cannot be imitated by permutations or by unitary matrices of finite size, if errors are measured on average.

**The generic left-orderable group is not hyperlinear.** This follows (see 3. below), and it decides, for left-orderable groups and for groups with unique products, the alternative stated in Corollary 1.3.7 of Goldbring, Kunnawalkam Elayavalli and Lodha, [arXiv:2006.14048](https://arxiv.org/abs/2006.14048): either all groups with the property are sofic, or the generic one is not. For torsion-free groups the alternative was already decided by Fournier-Facio's torsion-free group that is not sofic, [arXiv:2608.02025](https://arxiv.org/abs/2608.02025).

**The group.** Let `Q` be the group of all lifts of Thompson's circle group `T` to the line. The dyadic points of the circle are the rooms. `Q` moves the rooms; a recursion puts `Q` and the recursion itself into rooms. This gives a finitely generated perfect left-orderable group `A` with a copy of every `a in A` in every room, and one in all rooms at once. Take `A`, a second copy `A_o` of it for an outer room, and a central element `c` of infinite order. An HNN extension of `A x A_o x <c>` adds the element `sigma` that exchanges the outer room with all the others together, elements `p_k` that carry the outer room to room `k`, and a switch `x`. This group preserves a total order on the vertices of its Bass-Serre tree; together with left orders on the vertex stabilizers this orders the group.

**Consequences.**

1. There is a *finitely generated simple* left-orderable group that is not hyperlinear, since every countable left-orderable group lies in a finitely generated simple left-orderable group: Darbinyan and Steenbock, *Embeddings into left-orderable simple groups*, J. London Math. Soc. 105 (2022), Theorem 1 ([arXiv:2005.06183](https://arxiv.org/abs/2005.06183)).
2. Left-orderable groups have unique products. So the group ring of our group over every field has no zero divisors and only trivial units, and is directly finite: the group satisfies Kaplansky's conjectures, and it is not sofic.
3. *The generic left-orderable group is not sofic.* Goldbring, Kunnawalkam Elayavalli and Lodha, *Generic algebraic properties in spaces of enumerated groups* ([arXiv:2006.14048](https://arxiv.org/abs/2006.14048)), Corollary 1.3.7: for each property of a list that contains left-orderability and unique products, either all groups with this property are sofic, or the generic enumerated group with this property is not. The generic left-orderable group is not even hyperlinear: that a group is not hyperlinear is seen on a finite part of its multiplication table, so it is an open condition; and it is dense among left-orderable groups, since `H x G` is left-orderable for every left-orderable `H`. With unique products in the place of left-orderability the same argument works, since `H x G` has unique products if `H` and `G` have.
4. There is a *finitely presented* left-orderable group that is not hyperlinear, by Higman's embedding theorem inside left-orderable groups (Bludov and Glass): `fp-left-orderable-group-that-is-not-hyperlinear`.

**What was known.** Torsion-free groups that are not sofic: Fournier-Facio, [arXiv:2608.02025](https://arxiv.org/abs/2608.02025), and later ones; finitely generated torsion-free groups that are not hyperlinear: Zeng, [arXiv:2610.03424](https://arxiv.org/abs/2610.03424), Theorem 1.1(iii). The proofs that we have seen use infinite groups with property (T), or zero divisors in a group ring. Infinite left-orderable groups with property (T) are not known, and group rings of left-orderable groups have no zero divisors. We found no earlier left-orderable group that is not sofic, on arXiv, on the web or in this repository, and no place where the question is asked in print for left-orderable groups; the corollary in 3. states the alternative that is decided here (searched on 16 December 2026). For the smaller class of locally indicable groups Kielak and Sun remark that it was unknown whether they are sofic (Math. Ann. 390 (2024), 3567-3619, Introduction).

**Status.** Proved in `left-orderable-group-that-is-not-hyperlinear-proof` from `nonhyperlinear-by-copies-of-a-perfect-group`. A longer first version, with a fixed point theorem in the place of the minimax lemma, is at commit `9ae31fa7b`; it was read by three fresh AI agents of the project. The present shorter version was read by two of them. No human expert has read either.

**What stays open.** Whether all bi-orderable groups are sofic or hyperlinear. (For locally indicable groups the answer is no: `locally-indicable-group-that-is-not-hyperlinear`. The group `A` here is finitely generated and perfect, so it is not locally indicable; the proof there uses another group.) Whether our group is MF. With one more letter that doubles `c` one gets a left-orderable group that is neither MF nor hyperlinear: `left-orderable-group-that-is-not-mf`; that page also names a condition under which our group is not MF.
