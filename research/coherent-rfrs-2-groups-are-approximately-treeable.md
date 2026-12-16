---
rg: 2
id: coherent-rfrs-2-groups-are-approximately-treeable
kind: claim
title: For virtually RFRS groups of dimension at most two, coherent means that almost all 2-cells of the Cayley complex can be redrawn as in a tree
distinct_from:
  broken-2-cells-at-least-second-l2-betti-number: that defines the number of broken 2-cells and bounds it from below; this says for a large class of groups when it is zero.
  tree-defect-equals-second-l2-betti-in-dimension-two: that is the open question for all aspherical presentations; this answers it for virtually RFRS groups with b_2^(2) = 0.
---

*Broken* 2-cells and the *tree defect* `td(P)` are defined in `broken-2-cells-at-least-second-l2-betti-number`. A group is coherent if all its finitely generated subgroups are finitely presented.

**Theorem.** Let `G` be a finitely generated virtually RFRS group with `cd_Q(G) <= 2`, for example a torsion-free, virtually compact special group with a 2-dimensional classifying space. The following are equivalent:
1. `G` is coherent;
2. `b_2^(2)(G) = 0`;
3. `G` is virtually free-by-cyclic;
4. `G` is approximately treeable: some free probability-measure-preserving action of `G` has invariant forests that connect any given finite set of points of an orbit with probability as close to 1 as we like.

If `G` is finitely presented, they are also equivalent to
5. `td(P) = 0` for one, or for every, finite presentation `P` of `G`.

**What it means.** Coherence is a statement about subgroups, and `td(P) = 0` is a picture of one complex: every edge gets a detour, and then almost every 2-cell runs back along itself. In this class they say the same. In particular the question
`tree-defect-equals-second-l2-betti-in-dimension-two` has a positive answer for finitely generated virtually RFRS groups with `cd_Q <= 2` and `b_2^(2) = 0`. These groups are coherent, so finitely presented, and all of them have cost
`1 + b_1^(2) - b_0^(2)` (`few-broken-2-cells-make-a-group-cheap`).

**Question.** Fisher and Sanchez-Peralta state as Conjecture 1.1 that for groups of geometric dimension at most two coherence, `b_2^(2) = 0` and nonpositive immersions are equivalent. Does "approximately treeable" belong on this list? It implies `b_2^(2) = 0` for all
groups, and all torsion-free one-relator groups have `td = 0` (Son). A positive answer would make all these groups sofic.

**What is known and what is added.** The equivalence of 1, 2 and 3 is Corollary 1.6 of S. Fisher and P. Sanchez-Peralta, *Coherent RFRS groups*, arXiv:2603.16763v1 (with work of Feighn--Handel, Kielak--Linton and Fisher). That 4 implies 2 is Gaboriau's theorem (he writes "almost treeable", which is the same). Added here: 4 and 5 on the
list, which is a short step.

**Status.** Proved in `coherent-rfrs-2-groups-are-approximately-treeable-proof`.
