---
rg: 2
id: convex-polyhedra-need-many-edge-lengths
kind: claim
title: No fixed number of edge lengths suffices to realize all polyhedral graphs by convex polyhedra
---
**Statement.** For a polyhedral graph `G` (the graph of a convex polyhedron) let `KG` be its Kleetope: a new vertex is put into every face and joined to all vertices of the face. Let `K^m G` be the result of `m` such steps. If `G` is polyhedral, so is `KG`: put a sufficiently flat pyramid on every face of a convex polyhedron with graph `G`. So `K^m G` is polyhedral for every `m`.

1. If all faces of `G` are triangles and there are at least `24` of them, then every convex polyhedron with graph `K^m G` has at least `m/2 + 1` different edge lengths, for every `m >= 0`.
2. For every polyhedral graph `G` and every `m >= 2`, every convex polyhedron with graph `K^m G` has at least `m/2` different edge lengths.

So the smallest number of edge lengths with which a polyhedral graph can be realized by a convex polyhedron is unbounded.

**The question.** Eppstein asked it in *On Polyhedral Realization with Isosceles Triangles*, https://arxiv.org/abs/2009.00116 (version 1, Section 6, page 17; Graphs and Combinatorics 37, 2021): "Is the minimum number of edge lengths of convex realizations of polyhedral graphs bounded or unbounded? What about for non-convex realizations?" The statement answers the first of the two questions.

**In plain words.** Put a flat pyramid on every face of a polyhedron, then on every new face, and so on. If the result stays convex, its edges cannot all come from a small box of sticks: after `m` rounds at least `m/2` different lengths are needed.

**Known before.**

| Case | Who | Where |
|---|---|---|
| Two lengths are enough for infinitely many convex polyhedra, for example bipyramids, so many vertices alone do not force many lengths | known | discussed in Eppstein's paper, Sections 1 and 5 |
| Three lengths can be necessary: `K^i G` has no convex realization with only isosceles faces if `i` is large | Eppstein | the paper above, Section 3 and Section 6 |
| In every convex realization of `K^i G`, `i` large, some face is almost flat against its three neighbours, and everything that later steps put on this face stays almost flat | Eppstein | the paper above, Section 3, Lemmas 3 and 4 |
| `K^m G` needs at least `m/2` lengths, so no fixed number is enough | this page | [[convex-polyhedra-need-many-edge-lengths-proof]] |

The two lemmas in the third line are the nearest step towards an answer that we know. Together with a count of ranks like the one in our proof they should also show that no fixed number is enough; we have not written this out. The proof on this page does not use them, and it gives the number `m/2`.

We found no earlier answer (searches on 2026-12-16: this graph, web, arXiv and Zenodo through web search, work citing Eppstein's paper as far as the search showed it; no complete citation list was seen).

**Consequences.**

- *Growth.* For the tetrahedron `T` the graph `K^m T` has `n = 2·3^m + 2` vertices. So for every `n` of this form there is a polyhedral graph with `n` vertices that needs at least `(1/2) log_3((n-2)/2)` edge lengths.
- *Shapes of faces.* A triangle has at most three side lengths. So a convex polyhedron with graph `K^m G`, `m >= 2`, has at least `m/6` faces of which no two are congruent.
- *Higher dimension.* In every dimension `d >= 3` there are combinatorial types of convex polytopes that need arbitrarily many edge lengths: a polytope of the combinatorial type of a repeated pyramid over a polyhedron with graph `K^m G` has a three-dimensional face with this graph.

**What stays open.** How fast the necessary number grows with the number `n` of vertices: the lower bound here is of order `log n`, and the only upper bound we state is the number `3n - 6` of all edges. The question for non-convex polyhedra without self-crossings. The proof given here does not apply there, because it uses convexity. Eppstein shows that all Kleetopes of triangulations have non-convex realizations with isosceles faces. Isosceles faces alone do not bound the number of lengths, so this does not answer the question.
