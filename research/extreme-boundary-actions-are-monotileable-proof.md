---
rg: 2
id: extreme-boundary-actions-are-monotileable-proof
kind: route
title: Squeeze the complement of two small sets to two generic points and apply the ping-pong lemma
target: extreme-boundary-actions-are-monotileable
requires: [ping-pong-tile-lemma, micro-supported-groups-are-monotileable]
---
**Reduction to faithful actions (Chou).** *If a normal subgroup K of G and Ḡ = G/K are monotileable, so is G.* Let F ⊂ G be finite. Let T̄ be a finite tile of Ḡ that contains the image of F, let S ⊂ G be a set of representatives of T̄, and let C ⊂ G be a set of representatives of a set of centres of T̄. The finitely many k in K with ks in F for some s in S lie in a finite tile T_K of K, say K = ⊔ eT_K, e in E. Then T = T_KS contains F, and G = ⊔_{c,s} csK = ⊔_{c,s} cKs = ⊔_{c,e} ceT. So we may assume that the action is faithful.

**Y has no isolated point.** Suppose that {p} is open. Let C be a set of two points. It is closed, and C ≠ Y, since Y has at least three points. So gC ⊂ {p} for some g, which is impossible. Hence every nonempty open set is infinite.

**Case 1: some g ≠ 1 is the identity on a nonempty open set O.** Then the action is micro-supported. Let W be nonempty and open. There is h in G with h(Y \ O) ⊂ W. The element hgh⁻¹ is nontrivial and is the identity on hO, which contains Y \ W. By `micro-supported-groups-are-monotileable` G is monotileable.

**Case 2: for every g ≠ 1 the closed set {q : gq = q} has empty interior.** Let F ⊂ G be finite. We may assume that F is not empty. The union of the sets {q : bq = q} for b ≠ 1 in FF⁻¹ is closed with empty interior. Choose p_1 outside this union, and then p_2 outside this union and outside the finite set FF⁻¹p_1. Then the 2|F| points t⁻¹p_i, with t in F and i in {1, 2}, are distinct: if t⁻¹p_i = t'⁻¹p_j, then p_j = bp_i with b = t't⁻¹ in FF⁻¹; for i = j this gives b = 1, and i ≠ j is excluded by the choice of p_2, since FF⁻¹ is closed under inverses. Choose two more different points q_1, q_2, different from all of these. As Y is Hausdorff there are open sets W_i ∋ p_i and V_i ∋ q_i such that the 2|F| + 2 sets

t⁻¹W_i (t in F, i = 1, 2), V_1, V_2

are pairwise disjoint. In particular W_1 and W_2 are disjoint. Put K_i = Y \ V_i. This is a closed set different from Y, so there is z_i in G with z_iK_i ⊂ W_i.

We check the hypotheses of `ping-pong-tile-lemma` for F, z_1, z_2, K_i, W_i. Let {i, j} = {1, 2}. First,

(1) z_j⁻¹W_i ⊂ V_j.

Indeed, if w is in W_i and z_j⁻¹w is not in V_j, then w lies in z_jK_j ⊂ W_j, but W_i ∩ W_j = ∅.

- *z_1, z_2 are distinct and not in F.* If z_j = t in F, then t⁻¹W_i ⊂ V_j by (1), but t⁻¹W_i is nonempty and disjoint from V_j. If z_1 = z_2, then z_1(K_1 ∩ K_2) ⊂ W_1 ∩ W_2 = ∅, so K_1 ∩ K_2 = ∅ and Y = V_1 ∪ V_2, but the sets t⁻¹W_i are nonempty and disjoint from V_1 ∪ V_2.
- *Condition 1.* K_1 ∪ K_2 = Y since V_1 ∩ V_2 = ∅, and z_iK_i ⊂ W_i by the choice of z_i.
- *Condition 2.* The pieces are the sets t⁻¹W_i with t in F, which are pairwise disjoint and disjoint from V_1 and V_2, and the two sets z_1⁻¹W_2 ⊂ V_1 and z_2⁻¹W_1 ⊂ V_2.
- *Condition 3.* The pieces t⁻¹W_i with t in F lie in K_1, and z_j⁻¹W_i ⊂ V_j ⊂ K_i. Each K_i contains all the sets t⁻¹W_1 and t⁻¹W_2 with t in F. These are at least two nonempty disjoint sets. A piece t⁻¹W_i with t in F contains only one of them, and a piece in V_j contains none. So no K_i lies in a piece.

Hence F ∪ {z_1, z_2} is a tile of G. ∎
