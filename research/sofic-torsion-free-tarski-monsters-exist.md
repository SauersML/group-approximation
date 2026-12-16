---
rg: 2
id: sofic-torsion-free-tarski-monsters-exist
kind: claim
title: "There are sofic torsion-free Tarski monsters: every non-cyclic torsion-free cubulated hyperbolic group has quotients that are torsion-free Tarski monsters and locally embeddable into finite groups"
distinct_from:
  ersoy-nonsofic-tarski-monsters: "Ersoy constructs non-sofic Tarski monsters; here torsion-free ones that are sofic, even locally embeddable into finite groups"
---

A *torsion-free Tarski monster* is a finitely generated non-cyclic group in which every nontrivial proper subgroup is infinite cyclic. A finitely generated group is *LEF* (locally embeddable into finite groups) if it is a limit of finite groups in the space of marked groups; LEF groups are sofic.

**Theorem.** Let `G` be a torsion-free, non-elementary word hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex, for example a free group of rank 2, and let `Q ⊂ G` be finite. Then `G` has `2^aleph_0` pairwise non-isomorphic quotients `T` such that

1. `T` is a torsion-free Tarski monster, and `G -> T` is injective on `Q`;
2. `T` is the direct limit of a sequence of surjections of torsion-free hyperbolic groups that are virtually special, hence residually finite;
3. `T` is LEF, hence sofic.

**This answers the second half of Question 6.1** of K. Ersoy, *Non-sofic Tarski monsters*, arXiv:2610.42140v1: "Does there exist a sofic Tarski monster of prime exponent? Does there exist a sofic torsion-free Tarski monster?" The answer to the second question is yes. The first question, on prime exponent, is not touched.

**Remarks.** (a) `T` is simple: a proper normal subgroup `N ≠ 1` would be infinite cyclic, the centraliser of `N` would have index at most 2 and be cyclic, and `T` would be a torsion-free virtually cyclic group, so cyclic. So `T` is not residually finite and, being LEF, not finitely presented. It does not have property (T): a finitely generated group with (T) is a quotient of a finitely presented one with (T) (Shalom), so some stage would be an infinite group with (T) acting properly on a CAT(0) cube complex, which is impossible (Niblo–Reeves, *Groups acting on CAT(0) cube complexes*, Geom. Topol. 1 (1997)). (b) More generally `T` has every property of marked groups that is closed under limits and holds for
virtually special hyperbolic groups. (c) Together with Ersoy's theorem: whether a torsion-free Tarski monster is sofic is not decided by the subgroup structure.

**Earlier work.** The scheme of the construction (kill everything outside a two-generator subgroup, stage by stage, with control of centralisers) is Ol'shanskii's. Limits of cubulated hyperbolic groups were used by Osajda (*Residually finite non-exact groups*, arXiv:1703.03791) and Fournier-Facio (arXiv:2603.12095) for other purposes. Arzhantseva, *Asymptotic approximations of finitely generated groups*, proves weaker, "asymptotic" approximation properties of monsters. We found no earlier
answer to the question.
