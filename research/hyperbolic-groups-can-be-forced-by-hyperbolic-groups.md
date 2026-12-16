---
rg: 2
id: hyperbolic-groups-can-be-forced-by-hyperbolic-groups
kind: claim
title: "Every torsion-free hyperbolic group K lies in a torsion-free hyperbolic group G such that every group quasi-isometric to G contains K; for one-ended K this needs a torsion-free hyperbolic group that is not residually finite"
distinct_from:
  every-fg-group-can-be-forced-into-a-qi-class: "There K is any finitely generated group, but G contains two commuting copies of K, so it is not hyperbolic. Here G is hyperbolic if K is."
  qi-classes-with-no-group-that-can-be-imitated: "Part 1 there gives a hyperbolic quasi-isometry class without sofic groups. Here a given hyperbolic group K itself is a subgroup of every group in the class."
---

**In plain words.** Gromov asked whether all hyperbolic groups are residually finite: can every element be seen in a finite quotient? The answer is now known to be no, also for torsion-free groups. Here is what this means for somebody who looks from far away. If all torsion-free hyperbolic groups were residually finite, then none of them could make a finitely presented one-ended group `K` visible from far away: somebody who looks the same would not contain `K`. As they are not, every torsion-free hyperbolic group can be made visible by a torsion-free hyperbolic one.

**Theorem 1.** Let `K` be a torsion-free hyperbolic group. There is a torsion-free hyperbolic group `G` that contains `K`, with a finite classifying space, such that every finitely generated group quasi-isometric to `G` has a subgroup isomorphic to `K`.

**Theorem 2.** Let `K` be a finitely presented one-ended group, and let `G` be a residually finite hyperbolic group. Then `G` has a subgroup of finite index that has no subgroup isomorphic to `K`.

**So, among torsion-free groups, the two questions are one.** For every one-ended torsion-free hyperbolic group `K` the following are equivalent:

- some torsion-free hyperbolic group is not residually finite;
- there is a torsion-free hyperbolic group `G` such that every finitely generated group quasi-isometric to `G` contains `K`.

(From the second to the first: a subgroup of finite index is quasi-isometric to `G`, so by Theorem 2 `G` is not residually finite. From the first to the second: the proof of Theorem 1 works with any torsion-free hyperbolic group that is not residually finite, and this group enters only in the second step below. For a free group `K` the second statement needs no such group: every nonabelian free group of finite rank lies in every group quasi-isometric to it.) The first statement is true: `torsion-free-non-residually-finite-hyperbolic-group`.

**With torsion (a sketch).** Gromov's question is about all hyperbolic groups. The same proof seems to give: for every one-ended torsion-free hyperbolic group `K`, some hyperbolic group is not residually finite if and only if there is a hyperbolic group `G`, torsion allowed, such that every finitely generated group quasi-isometric to `G` contains `K`. From right to left this is Theorem 2. From left to right one uses, as the group glued in, a nontrivial hyperbolic group without proper subgroups of finite index, which exists then by Kapovich and Wise. This was proposed by the reader of the proof and has not been checked by anybody else.

**Corollary.** Let `Prop` be a property that depends only on the isomorphism class and passes to subgroups. If some torsion-free hyperbolic group does not have `Prop`, then there is a torsion-free hyperbolic group `G` such that no finitely generated group quasi-isometric to `G` has `Prop`.

**What it cannot do.** No hyperbolic group contains all torsion-free hyperbolic groups, because their cohomological dimensions are not bounded. So one hyperbolic `G` can force finitely many torsion-free hyperbolic groups at once (take their free product), but not all of them.

**Three steps.** As in `every-fg-group-can-be-forced-into-a-qi-class`, with other tools, because commuting copies are not allowed now.

1. *Hide `K` from finite central kernels.* Take a finite aspherical complex `X` with fundamental group `K`, and fill it with a cone. The cone kills all homology, but also `K`. Relative strict hyperbolization replaces the cone by a negatively curved filling: the homology still dies, and `K` survives.
2. *Hide it from finite index.* Glue in copies of a hyperbolic group that is not residually finite, along elements that no finite quotient can see.
3. *Make it visible.* Put the result into a hyperbolic group that is rigid from far away (`every-fg-group-embeds-in-a-qi-rigid-group`).

**What was known.** Relative strict hyperbolization: R. Charney and M. Davis; M. Davis, T. Januszkiewicz and S. Weinberger; relative hyperbolicity by I. Belegradek, https://arxiv.org/abs/math/0509490. Finitely many conjugacy classes of images in a hyperbolic group: M. Gromov and T. Delzant. A torsion-free hyperbolic group that is not residually finite: OpenAI, 23 September 2026; one that is not sofic: H. Sandhu and A. Thom, https://arxiv.org/abs/2610.24836. Other equivalent forms of Gromov's question: I. Kapovich and D. Wise, *The equivalence of some residual properties of word-hyperbolic groups*, J. Algebra 223 (2000); I. Agol, D. Groves and J. Manning, https://arxiv.org/abs/0802.0709. Theorem 2 is a short consequence of the finiteness theorem and probably known to experts. We made about ten short web searches on 16 December 2026, read mostly excerpts, and found no statement of this kind; no priority is claimed.

**Status.** Written proof by an AI agent, checked by one AI reader; afterwards the title and the plain words were narrowed to torsion-free groups, and missing words named in the review were added. No human expert and no proof assistant has checked it.
