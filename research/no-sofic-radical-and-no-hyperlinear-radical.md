---
rg: 2
id: no-sofic-radical-and-no-hyperlinear-radical
kind: claim
title: There is no sofic radical and no hyperlinear radical, since a finitely presented group that is not hyperlinear can be the product of two normal free subgroups
distinct_from:
  normal-rf-subgroups-product-can-be-nonhyperlinear: that is an earlier example from the pair of Kun and Thom, with an abelian intersection of the two normal subgroups; here they are free, the group is finitely presented, and the proof is shorter.
  every-group-in-product-of-two-normal-free-subgroups: that is the general statement behind this one.
  sofic-radical-soficization: that is about the smallest normal subgroup with sofic quotient, which always exists; this is about a largest normal sofic subgroup.
---
**Statement.** There is a finitely presented group `P` with normal free subgroups `N_1` and `N_2` such that `P = N_1 N_2` and `P` is neither sofic nor hyperlinear. An example is `P = 2V * Z`, where `2V` is Brin's group.

Consequently `P` has no largest normal sofic subgroup and no largest normal hyperlinear subgroup. It has at least two maximal ones of each kind.

**The question it answers.** V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, p. 23, Open question 11.1 (Pierre de la Harpe):
"Can one define the sofic radical or the hyperlinear radical of a group?" The model is the amenable radical, "a unique maximal (closed) amenable normal subgroup". The survey continues: "This requires proving the following permanence property:
if N1, N2 ⊳ G are two normal sofic (respecively hyperlinear) subgroups of G, then the group N1N2 is sofic (resp., hyperlinear)."
The answer is no for both, already for free `N_1` and `N_2`.

**The question was equivalent to a better known one, by a theorem of 1965.** Every group embeds in a product of two normal free subgroups. This is a theorem of Hall and Hartley, quoted in 1965 by Baumslag, Kovács and Neumann; the source and a proof are in `every-group-in-product-of-two-normal-free-subgroups`. So the permanence property holds if and only if all groups are sofic (respectively hyperlinear), and the same is true for the existence of the radical in all groups. Hence the answer follows at once from their theorem and any group that is not sofic, respectively not hyperlinear.

**How hard it is.** Short once a finitely presented nonsofic group is known; for the hyperlinear half, once a finitely presented group is known that is not hyperlinear. All the depth is in the existence of a group that is not hyperlinear. That existence was first announced by Jihao Liu (*Nonhyperlinear groups exist*, 2026-09-20), after a conditional construction of Andreas Thom.
This page uses the proof for `2V` and for a finitely presented lamp group in this repository, which is in Lean without hypotheses.

**Lean** (on main since 15ddc6deb). `GroupApproximation/Sofic/SoficRadicalQuestion.lean`: `exists_product_of_normal_free_not_hyperlinear`, `exists_no_sofic_radical_no_hyperlinear_radical`, and the equivalences `forall_isSofic_sup_free_iff`, `forall_isHyperlinear_sup_free_iff`, `forall_isSofic_sup_iff`, `forall_isHyperlinear_sup_iff`, `forall_exists_soficRadical_iff`, `forall_exists_hyperlinearRadical_iff`.
The Lean example uses the finitely presented lamp group of `GroupApproximation/TwoTapes/Lamps/FinitePart.lean` in place of `2V`. There are no hypotheses, and the only axioms are propext, Classical.choice and Quot.sound.

**What it does not say.** The other meaning of "sofic radical", the smallest normal subgroup with sofic quotient, is not affected. If one of the groups `N_i / (N_1 ∩ N_2)` is amenable and both `N_i` are sofic, then `N_1 N_2` is sofic (Elek and Szabó); in the example here both quotients are isomorphic to `2V`.
