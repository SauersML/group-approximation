---
rg: 2
id: pd3-groups-in-division-rings-are-almost-coherent
kind: claim
title: A three-dimensional Poincare duality group whose integral group ring embeds in a division ring is almost coherent (every finitely generated subgroup is FP_2)
---

Let `G` be a Poincare duality group of dimension 3 over `Z`.

**Theorem.** If `Z[G]` embeds in a division ring, then every finitely generated subgroup of `G` is of type `FP_2`. This applies if `G` is locally
indicable (Jaikin-Zapirain and Lopez-Alvarez), and if `G` satisfies the strong Atiyah conjecture.

**Main lemma (no condition on the group ring).** Let `G` be orientable, `H` an infinite subgroup, and `D` a ring that contains `Z[H]` and in which `h - 1` is invertible for every
`h != 1` in `H`. Then `H_2(H; D)` embeds in `H^1(H; D)`. For the ring of affiliated operators this gives `b_2^(2)(H) <= b_1^(2)(H)` for every finitely generated
infinite subgroup `H` of every orientable Poincare duality group of dimension 3.

**Corollary.** If `G` has infinite abelianization, then these are equivalent: (1) `G` is almost coherent; (2) `G` is locally indicable; (3) `Z[G]` embeds in a division ring.
Here (1) => (2) is Theorem 11.3 in Hillman's book named below, (2) => (3) is the theorem of Jaikin-Zapirain and Lopez-Alvarez, and (3) => (1) is the theorem above.

**Why it matters.** Fundamental groups of 3-manifolds are coherent, by Scott. Whether duality groups of dimension 3 are coherent, or at least almost coherent, is question (12) in the list of open problems in J. A. Hillman, *Poincare Duality in
Dimension 3*, Open Book Series 3 (2020). M. Boileau and S. Boyer, *On the Tits alternative for PD(3) groups* (arXiv:1710.10670v3), call it an open question too, and assume almost coherence. The theorem gives the weaker half
of that question for the groups named above. It does not show that `G` is coherent.

**What it does not do.** It does not settle Wall's question `every-pd3-group-is-a-3-manifold-group`. If `G` maps onto `Z`, it splits over a finitely generated subgroup, which is now known to be `FP_2`. It is still open whether one can
choose this subgroup to be a closed surface group, and whether the cutting stops. If no subgroup of finite index maps onto `Z`, the theorem gives no way to begin. In dimension 4 the statement is false: the product of two surface groups of genus at
least 2 has finitely generated subgroups that are not `FP_2`.

**Status.** Proof in `pd3-groups-in-division-rings-are-almost-coherent-proof`, checked line by line by one AI reader. No human expert has read it, and there is no Lean proof. The method after the main lemma is that of
A. Jaikin-Zapirain and M. Linton, *On the coherence of one-relator groups and their group algebras* (arXiv:2303.05976), who treat groups of dimension two whose second L2-Betti number is 0. We did not find the theorem elsewhere. We looked on
2026-12-16 in Hillman's book and question list (arXiv:1608.01407), in the paper of Boileau and Boyer, in three papers on coherence from 2023 to 2026, and in a few web searches. The 2026 problem list *K3* was not searched for it.
