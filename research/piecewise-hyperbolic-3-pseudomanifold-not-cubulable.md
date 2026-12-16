---
rg: 2
id: piecewise-hyperbolic-3-pseudomanifold-not-cubulable
kind: claim
title: "Some closed 3-pseudomanifolds made of hyperbolic polyhedra are locally CAT(-1), but their groups do not act properly on any CAT(0) cube complex (a question of Manning and Ruffoni)"
distinct_from:
  triangle-complexes-in-closed-cat-minus-one-manifolds: that is dimension 4 and higher and gives manifolds; this is dimension 3, where some links must be surfaces of higher genus
  smooth-cat-minus-one-n-manifolds-not-riemannian: that is about Riemannian metrics on manifolds; this is about actions on cube complexes of the groups of 3-pseudomanifolds
---

A *closed 3-pseudomanifold* is a finite connected 3-dimensional polyhedral complex in which the link of every vertex is a connected closed orientable surface, of any genus. *Piecewise hyperbolic* means that the cells are compact convex hyperbolic polyhedra, glued by isometries of their faces.

**Theorem 1.** Let `K` be a finite connected simplicial complex of dimension 2 such that every vertex and every edge lies in a triangle, the vertices have colors `0, 1, 2` with different colors at the ends of every edge, and no vertex link has a cycle with fewer than 8 edges. Give every triangle the metric of the hyperbolic triangle with three angles `pi/4`.
Then there is a closed 3-pseudomanifold `P` with a piecewise hyperbolic metric that is locally CAT(-1), and `P` contains `K`, with its metric, as a locally convex subcomplex. The link of `P` at a vertex `w` of `K` is a surface that contains the link of `w` in `K` as a subgraph; the link at every other point of `P` is a 2-sphere or one of these surfaces again.

**Theorem 2.** There are closed 3-pseudomanifolds `P_1, P_2, ...` with piecewise hyperbolic metrics that are locally CAT(-1), such that

1. `pi_1(P_k)` is word-hyperbolic and contains an infinite quasiconvex subgroup with property (T);
2. so `pi_1(P_k)` has no proper action by cubical isometries on a CAT(0) cube complex, in particular it is not cubulable; it does not have the Haagerup property, and it is not virtually RFRS;
3. the Euler characteristic of `P_k` is at least `k`, and every vertex link of `P_k` that is not a 2-sphere has genus at least `k`.

Route: `piecewise-hyperbolic-3-pseudomanifold-not-cubulable-pf`.

**The question.** J. Manning and L. Ruffoni, *Incubulable hyperbolic 3-pseudomanifold groups*, arXiv:2601.02655, construct closed 3-pseudomanifolds with a locally CAT(-1) metric that have the properties in Theorem 2. Their metric is not piecewise hyperbolic. In Section 6 they write: "Finally, we ask whether cubulability can be ensured if the metric is sufficiently nice, say polyhedral, i.e., piecewise hyperbolic",
and ask: "Is there a variant of our construction using polyhedral metrics?" Theorem 2 says yes, in the sense of another construction, from the same kind of complex, with the same conclusions; we do not say that their own spaces have piecewise hyperbolic metrics. So a piecewise hyperbolic metric does not ensure cubulability.

**What is different from their construction.** They remove neighborhoods of the vertices from a triangle complex, thicken the rest to a handlebody, make it a hyperbolic 3-orbifold with mirrors and totally geodesic boundary, pass to a finite cover that is a manifold, and cone off its boundary; the metric near the cone points is not made of polyhedra. Here all of `P` is glued from copies of one compact hyperbolic 3-manifold with corners, and the singular points appear by themselves, as points where many copies meet.
The complex `K` keeps its own metric.

**Status** (2026-12-16): an AI agent of the same project, who did not write it, read the claim and the proof in full, derived the steps again for `n = 3`, and says "correct". Its repairs concerned the description of other work; small additions to the wording of the claim and the proof followed. Part 3 of Theorem 2 was then made stronger, and the same agent read the changed parts again and confirms them. A small program of that agent tested the combinatorics of the pattern on five small complexes, which are not those of Theorem 2. No human expert has reviewed it, and it is not formalized.

**Credit.** The question, the idea to put a 2-complex with property (T) and links of large girth into a 3-pseudomanifold, and the list of consequences in part 2 are from Manning and Ruffoni. The proof is the one of `triangle-complexes-in-closed-cat-minus-one-manifolds`, with surfaces in the place of spheres. The complexes `K` are those of `large-links-do-not-give-riemannian-metrics`, with the bipartite double covers of graphs of Lubotzky, Phillips and Sarnak as links.

**What is not claimed.** We do not say that `P_k` without its singular points is the interior of a hyperbolic 3-manifold with totally geodesic boundary. Nothing is said about their other questions, about residual finiteness, commensurability classes, low genus, or property (T) for the whole group.

**Searched** on 2026-12-16: this graph, and the web and arXiv by five web searches, for piecewise hyperbolic metrics on 3-pseudomanifolds with groups that are not cubulable and for texts that mention the paper. The searches showed no paper that answers the question. We could not look at a list of the papers that cite it; MathSciNet and Google Scholar were not searched. We found no earlier answer.
