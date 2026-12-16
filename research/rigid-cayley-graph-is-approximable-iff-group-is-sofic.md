---
rg: 2
id: rigid-cayley-graph-is-approximable-iff-group-is-sofic
kind: claim
title: If a transitive graph is a limit of finite graphs and its symmetry group has a compact open normal subgroup, then the quotient by this subgroup is sofic (the discrete case was known here before)
distinct_from:
  rigid-graphs-are-limits-iff-their-group-is-sofic: that is the earlier page with the discrete case, for all graphs with finitely many orbits; parts 1 to 3 here are contained in it. Part 4 here allows infinite compact stabilizers.
  one-cayley-graph-for-a-sofic-and-a-nonsofic-group: that shows that one bare Cayley graph can hide nonsoficity; this shows that a rigid Cayley graph cannot.
---
**What was here before this page.** Parts 1 to 3 are contained in `rigid-graphs-are-limits-iff-their-group-is-sofic`, Theorem 1 and Corollary 3, which is more general: finitely many orbits instead of one. The first version of this page did not mention it; that was a mistake in the search. New here is part 4. We keep the short proof of the discrete case, because part 4 is built on it.

**In plain words.** Take the network of a group and forget the colours of the arrows. If the network is so irregular that only finitely many symmetries fix a point, then the colours can be found again, up to finitely many choices, by looking at a large enough neighbourhood of each point. This also works in a finite imitation of the network, at every place that looks right. If we replace each point of the imitation by one copy for each choice, we get a coloured imitation. Every finitely generated group has a network of this rigid kind.

**Setting.** Graphs, `Cay(G,S)` and convergence of finite graphs to a vertex-transitive graph are as in `one-cayley-graph-for-a-sofic-and-a-nonsofic-group`: no labels, no directions. `Aut(X)` carries the topology of pointwise convergence. For a connected locally finite graph `X` it is discrete exactly if the stabilizers of vertices are finite.

**Theorem.**

1. Let `X` be a connected, locally finite, vertex-transitive graph with discrete `Aut(X)`. If `X` is a limit of finite graphs, then `Aut(X)` is sofic. So every group that has `X` as a Cayley graph is sofic.
2. Let `X` be a Cayley graph, of finite degree, of the finitely generated group `G`, with discrete `Aut(X)`. Then `X` is a limit of finite graphs if and only if `G` is sofic.
3. A finitely generated group is sofic if and only if **all** its Cayley graphs of finite degree are limits of finite graphs. If it is not sofic, then it has a Cayley graph of finite degree that is unimodular, vertex-transitive and not a limit of finite graphs.
4. (*Sharper form of part 1.*) Let `X` be a connected, locally finite, vertex-transitive graph, and let `C` be a compact open normal subgroup of `Aut(X)`. If `X` is a limit of finite graphs, then `Aut(X)/C` is sofic. So if a group `G` has `X` as a Cayley graph and has no finite normal subgroup other than 1, then `G` is sofic.

"All" cannot be replaced by "one" in part 3 (`soficity-not-visible-in-unlabelled-cayley-graphs`, which rests on Thom's preprint, arXiv:2612.24298v1). The example there also shows that part 4 cannot say more: for the graph of that example, built over a rigid graph of `Sp(2g,Z)`, the quotient `Aut(X)/C` is `Sp(2g,Z)` (in a rigid infinite graph no two vertices have the same closed neighbourhood, since exchanging them would be a symmetry that fixes the other points; so the clusters are exactly the classes of vertices of `X` with equal closed neighbourhood, each automorphism permutes them, `C` is the product of the symmetric groups of the clusters, and `Aut(X)/C` is the automorphism group of the rigid graph), and the finite normal subgroup in `C` is what the pictures do not show.

**A warning.** If the stabilizers in `Aut(X)` are finite but not trivial, the labels of `G` need not fit on the given pictures themselves, only on finitely many copies of each point. An example, the product of a rigid graph with a triangle, is in the review of the route `large-balls-fix-the-labels-of-a-rigid-graph`. (Timár's Theorem 3 is an earlier example of labels that do not fit, for a graph with infinite stabilizers.)

**Comparison.** That every finitely generated group has a Cayley graph of finite degree with discrete automorphism group is a theorem of P.-H. Leemann and M. de la Salle (arXiv:2010.06020, Corollary 1.3; without virtually abelian groups even with trivial stabilizers, Theorem 1.1). A. Thom (arXiv:2502.06144v1, Lemma 3 and Theorem 4) used the same idea, that a rigid graph fixes its labels locally, for finite graphs in which every place is right: for a finitely presented group with trivial stabilizers such graphs come from subgroups of finite index. Before that, M. de la Salle and R. Tessera (arXiv:1508.02247, Corollary K) showed for finitely presented groups with an element of infinite order: if all Cayley graphs have finite models in which every ball is right, then the group is residually finite. The present statement is the version in which almost all places are right. T. Gelander (arXiv:2610.08581v2, Sections 4 and 5) codes the labels of a nonsofic group in the shape of a regular graph on which it acts with finitely many orbits; part 3 gives graphs that are vertex-transitive. Whether every unimodular transitive graph is a limit of finite graphs is called a central open question in Á. Timár, arXiv:1103.4968v3, page 2; since nonsofic finitely generated groups exist (`finitely-presented-nonsofic-group-exists`), part 3 answers it with no, already for Cayley graphs.

**What we searched.** See `one-cayley-graph-for-a-sofic-and-a-nonsofic-group`. We found no earlier statement of part 4, but the proof is short and the statement may be known to experts.
