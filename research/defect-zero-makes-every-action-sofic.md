---
rg: 2
id: defect-zero-makes-every-action-sofic
kind: claim
title: "If almost all 2-cells of a group can be saved, then all its measure-preserving actions and all its actions on countable sets are sofic; so this holds for one-relator groups"
distinct_from:
  paunescu-sofic-action-class-permanence: that lists known members of the class of groups with only sofic measure-preserving actions; this adds all groups with tree defect zero, for example all one-relator groups.
  all-actions-sofic-groups-closed-under-free-products: that is about actions on sets and proves closure properties; this gives new members for both kinds of actions.
  amenable-kernels-keep-tree-defect-zero: that shows how to find groups with defect zero; this shows what defect zero gives beyond soficity of the group.
---

*Defect zero* is defined in `amenable-kernels-keep-tree-defect-zero`. A probability-measure-preserving action of `G` on `(O, nu)` is *sofic* if its crossed product embeds, with its trace, in an ultraproduct of matrix algebras such that functions go to diagonal matrices and group elements to permutation matrices (Paunescu, arXiv:1002.0605v5, Definition 1.4). An action on a countable set is *sofic* if it
has finite models in the sense of Gao, Kunnawalkam Elayavalli and Patchell (arXiv:2401.04945, Definition 2.1).

**Theorem.** Let `G` have defect zero.
1. Every probability-measure-preserving action of `G` is sofic.
2. Every action of `G` on a countable set is sofic.
3. For every action of `G` on a countable set `I` and every sofic group `A`, the wreath product of the direct sum of copies of `A` over `I` with `G` is sofic.

**Idea.** A detour that replaces the edge from `x` to `sx` spells a word with the same value `s` in `G`. So it moves a point of any other `G`-space to the same place as `s` does. So one rerouting serves for all actions of `G` at once: the action is carried along, and what comes out is contained in a free action of a free group. Those have finite models.

**What it means.**
- *How to use it.* To find finite models for an action of `G`, it is enough to show that `G` has defect zero. The action itself does not matter. For ways to show defect zero see `amenable-kernels-keep-tree-defect-zero` and `leading-edges-save-2-cells`.
- *One-relator groups.* All their actions are sofic, on probability spaces and on countable sets, also if the group is not residually finite.
- *It is more than soficity.* There are residually finite groups with actions that are not sofic (Kun and Thom, arXiv:2608.06222v3; see `kun-thom-nonsofic-wreath`). So such groups have positive defect. We have the implications

      treeable  =>  approximately treeable  =>  defect zero  =>  all actions sofic  =>  sofic.

  The first, the second and the last one cannot be reversed.
- *The product of two free groups of rank two* has positive defect. Whether all its actions are sofic is open (`f2xf2-in-paunescu-class`).

**Open.** Is there a group with positive defect for which all actions are sofic?

**What is known and what is added.** For treeable groups statement 1 is a theorem of Alpeev (arXiv:1706.01864, Theorem 5.1), for free groups one of Elek and Lippner and of Paunescu. The proof here follows Son's proof that defect zero gives soficity (arXiv:2610.02213v3, Lemma 3.1) and adds one factor. Statement 3 follows from 2 by Theorem A of Gao, Kunnawalkam Elayavalli
and Patchell. Parts of statement 2 are known too: all actions on countable sets are sofic for amenable groups and for free groups (Gao, Kunnawalkam Elayavalli and Patchell, Theorems 2.17 and 2.19), and for all LERF groups, for example surface groups and limit groups (D. Gao, *All actions of LERF groups on sets are sofic*, arXiv:2402.17150). Statement 1 is known for amenable groups and passes to amalgams over amenable subgroups (Paunescu, Proposition 3.4 and Theorem 3.9). We found no earlier source for statement 1 or 2 for all groups with defect zero, or for all one-relator groups (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `defect-zero-makes-every-action-sofic-proof`.
