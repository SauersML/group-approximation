---
rg: 2
id: sofic-action-permanence-in-three-families
kind: claim
title: The recorded permanence operations for sofic actions reach, among right-angled Artin groups, exactly the chordal ones, among finitely generated two-dimensional virtually RFRS groups, exactly the coherent ones, and among rank-one lattices, exactly those of SL(2,R) and SL(2,C)
distinct_from:
  sofic-action-permanence-stops-at-higher-l2-betti: that is the general bound on the recorded operations; this works out which groups of three families they reach.
  hyperbolic-3-manifold-groups-in-paunescu-class: that says that lattices in PSL(2,C) have only sofic actions; this gives the exact reach of the operations in three families.
  chordal-abelian-graph-products-hs-stable: that is about Hilbert-Schmidt stability of graph products of abelian groups over chordal graphs, proved by Spaas, https://arxiv.org/abs/2603.02058, Corollary 10; this is about soficity of actions.
---

`S` and `S_0` are as in `sofic-action-permanence-stops-at-higher-l2-betti`: `S` is the class of countable groups all of whose p.m.p. actions are sofic, and `S_0`, contained in `S`, is the class that the recorded permanence operations reach.

**Statement.**

1. *Right-angled Artin groups.* Let `D` be a finite simple graph and `A(D)` its right-angled Artin group. The following are equivalent: (a) `D` is chordal, that is, it has no induced cycle of length at least 4; (b) `A(D)` is in `S_0`; (c) `A(D)` is coherent.
2. *Dimension two.* Let `G` be a finitely generated virtually RFRS group with `cd_Q(G) <= 2`. The following are equivalent: (a) `b_2(G) = 0`; (b) `G` is in `S_0`; (c) `G` is coherent; (d) `G` is virtually free-by-cyclic.
3. *Rank one.* Let `L` be a connected simple Lie group with finite center and real rank one, and `G` a lattice in `L`. Then `G` is in `S_0` if and only if `L` is locally isomorphic to `SL(2,R)` or `SL(2,C)`.
4. *Test cases.* If `D` has an induced cycle `C_n`, `n >= 4`, and `A(C_n)` has a nonsofic action, then so has `A(D)`. So the chordal graphs are exactly the graphs `D` for which `A(D)` has only sofic actions if and only if `A(C_n)` has a nonsofic action for every `n >= 4`. Here `A(C_4) = F_2 x F_2`.

**What is new and what is known.** Only the statements about `S_0` and item 4 are added here.
- In item 1, (a) and (c) are equivalent by Droms. In item 2, (a), (c) and (d) are equivalent by Fisher, Linton and Sanchez-Peralta, *Coherent RFRS groups*, https://arxiv.org/abs/2603.16763, Corollary 4.1, a preprint of 2026.
- That chordal right-angled Artin groups, finitely generated virtually free-by-cyclic groups and lattices in `SL(2,R)` and `SL(2,C)` have only sofic actions follows from work in print, through another property. They have property MD: Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, Theorem A.15, for lattices after passing to a torsion-free subgroup of finite index (Lemma A.6 there); for surface groups and virtually fibered closed hyperbolic 3-manifolds see also the survey of Burton and Kechris, https://arxiv.org/abs/1611.07921, Section 5, item (5). Property MD makes all actions sofic; see Alekseev and Thom, https://arxiv.org/abs/2512.15494, after Corollary E.

**What it means.** For these families the reach of the operations can be read off from the graph, from one Betti number, and from the Lie algebra. In families 1 and 2 it is the same as coherence. This is an observation about these families and not a claim about all groups.

**What does not follow.** It is open whether `A(D)` has a nonsofic action for any nonchordal `D`. For lattices in `SO(n,1)`, `n >= 4`, `SU(n,1)` and `Sp(n,1)`, `n >= 2`, and `F_4(-20)`, no answer is known to me. Property MD does not help for graphs with an induced square, because `F_2 x F_2` fails it. For the pentagon even the weaker property FD is an open question (Fournier-Facio and Willett, Question 1.7). If all actions of all the groups `A(C_n)` were sofic, the operations would still not reach all graphs: `A(C_n)` has a two-dimensional classifying space, so they would keep `b_k = 0` for `k >= 3`, while `F_2 x F_2 x F_2` has `b_3 = 1`.
