---
rg: 2
id: sofic-action-permanence-stops-at-higher-l2-betti
kind: claim
title: Every group built from amenable and treeable groups by the permanence operations recorded here for sofic actions has vanishing L2-Betti numbers in all degrees at least 2, and so do all subrelations of its free actions
distinct_from:
  paunescu-sofic-action-class-permanence: that records which operations keep all actions sofic; this gives an invariant that bounds what those operations can reach.
  f2xf2-in-paunescu-class: that asks whether all actions of F2 x F2 are sofic, and notes that this group is not treeable; this shows that no combination of the recorded operations reaches it.
  paunescu-class-is-measure-equivalence-invariant: that is one of the operations; this treats all of them together.
---

**Definition.** Let `S` be Paunescu's class: the countable groups all of whose p.m.p. actions are sofic (https://arxiv.org/abs/1002.0605, Definition 3.2). Let `S_0` be the smallest class of countable groups that contains all amenable groups and all treeable groups (groups with a free p.m.p. action whose orbit relation is treeable) and is closed under

- subgroups, and measure equivalence;
- amalgamated products and HNN extensions over amenable subgroups;
- extensions with amenable quotient: if `N` is normal in `G`, `N` is in the class and `G/N` is amenable, then `G` is in the class;
- increasing unions.

**Statement.**

1. `S_0` is contained in `S`: if `G` is in `S_0`, every p.m.p. action of `G` is sofic.
2. Let `G` be in `S_0`. For every free p.m.p. action of `G` on a standard probability space `X`, every Borel set `A` in `X` of positive measure and every Borel subrelation `T` of the orbit relation restricted to `A`, the L2-Betti numbers `b_k(T)` are `0` for all `k >= 2`.
3. In particular, if `G` is in `S_0` and `H` is a subgroup of `G`, or `H` is measure equivalent to a subgroup of `G`, then `b_k(H) = 0` for all `k >= 2`.

**What it means.** `S_0` collects the operations, recorded in the graph on 2026-12-15 or proved in Section 1 of the proof, under which soficity of all actions is known to pass on. These operations do not reach a group with a nonzero L2-Betti number in some degree `k >= 2`, or with such a subgroup. The first example is `F_2 x F_2`, where `b_2 = 1`. So `f2xf2-in-paunescu-class` cannot be settled positively by combining these operations.

**What does not follow.** A group outside `S_0` need not have a nonsofic action. The vanishing is necessary for membership in `S_0`, and is not claimed to be sufficient. I know of no subgroup of `SL_3(Z)`, and no subrelation of a free action of it, with a nonzero L2-Betti number in a degree `k >= 2`. So, as far as I know, items 2 and 3 do not decide whether `SL_3(Z)` is in `S_0`. Property (T) does: no infinite Kazhdan group is in `S_0`, by `sofic-action-permanence-misses-kazhdan-groups`. (`SL_4(Z)` is not: it contains `SL_2(Z) x SL_2(Z)`, with `b_2 > 0`.)

**Property MD.** A residually finite group whose finite actions are dense in the space of its actions (property MD of Kechris) also has only sofic actions; this is stated for example by Alekseev and Thom, https://arxiv.org/abs/2512.15494, after Corollary E. This is a separate method. It does not reach `F_2 x F_2` either, which fails property MD because of the negative solution of the Connes embedding problem (Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, after Question 1.6, for the weaker property FD). The examples listed in the survey of Burton and Kechris, https://arxiv.org/abs/1611.07921, Section 5, items (1) to (5), are obtained from amenable and free groups by free products, subgroups, finite-index overgroups and extensions with amenable quotient, so they are in `S_0`. It is not shown here that every group with property MD is in `S_0`.

**Credit.** The operations are due to Paunescu (amenable and free groups, amalgams; treeable groups in his Proposition 3.8 and the proof of Theorem 3.9, after Elek and Lippner), Alpeev, https://arxiv.org/abs/1706.01864 (subgroups), and earlier claims in this graph (measure equivalence, amenable quotients). Increasing unions and HNN extensions are treated in Section 1 of the proof. The claim on amenable quotients, used in item 1, is still marked unreviewed there. The Betti numbers of relations are due to Gaboriau. He notes, right after Corollaire 5.13 of his 2002 paper, that a free action of a product of two noncyclic free groups is not an increasing union of treeable relations; this is a direct precursor. Three short web searches on 2026-12-15 found no statement of this kind. This is not a priority claim.
