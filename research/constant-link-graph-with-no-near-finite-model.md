---
rg: 2
id: constant-link-graph-with-no-near-finite-model
kind: claim
title: Some finite graph is the neighbourhood of every vertex in a Cayley graph but not of almost every vertex in any finite graph of bounded degree
---

Graphs are simple. The *link* of a vertex `v` of a graph `H` is the subgraph `H[N(v)]` induced on the neighbours of `v`.

**Statement.** There are a finite graph `L` and a number `delta > 0` such that

1. there is an infinite Cayley graph of a finitely presented group in which the link of every vertex is isomorphic to `L`;
2. for every finite graph `H`,
   `sum over the vertices v of H whose link is not isomorphic to L of (1 + deg v)  >=  delta |V(H)|`.

So in a finite graph of maximum degree at most `D`, at least a fraction `delta/(1+D)` of the vertices have a link different from `L`.

**The degree weight cannot be dropped.** Join `L` completely to `M` new pairwise non-adjacent vertices. Each new vertex has link
exactly `L`, so the fraction of vertices with link `L` tends to 1 as `M` grows. The old vertices have degree at least `M`; they are bad once `M > |V(L)|`.

**What it adds.** The question which finite graphs are links goes back to Zykov (1963, the Trahtenbrot--Zykov problem). It was known that
some `L` is the constant link of an infinite vertex-transitive graph and of no finite graph (Brown and Connelly, *On graphs with a constant
link II*, Discrete Math. 11 (1975), as quoted in the introduction of versions 1 to 3 of Benjamini and Ellis, https://arxiv.org/abs/1409.7587v3; the current version no longer has this passage). Here the infinite graph is a Cayley graph, so it
obeys the mass transport principle and no double count separates it from finite graphs; and the failure is robust, not only exact.
Thom, https://arxiv.org/abs/2502.06144, gives Cayley graphs with no finite graph having all `r`-balls equal to theirs, for large `r`; that is
the exact version at a large radius. Gelander, https://arxiv.org/abs/2610.08581, Propositions 4.1 and 4.3, encodes a nonsofic group in an
unlabelled quasi-transitive graph, again using balls of large radius.

**Dependence.** Only the existence of a finitely presented nonsofic group is used. `L` is explicit once three things are given: a finite presentation of a nonsofic
group, one element killed by all its homomorphisms to metric ultraproducts of finite symmetric groups, and the multiplication table of a ball. For a finitely presented simple nonsofic group any nontrivial element will do and the word problem is solvable, so `L` is computable. Nothing here
depends on the claims about Brin's group 2V; if 2V is nonsofic, its presentation gives one such `L`.

Literature searched on 2026-12-15; no earlier statement of 1 and 2 together was found. This is not a priority claim.
