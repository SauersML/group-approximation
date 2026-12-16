---
rg: 2
id: aspherical-3-pseudomanifold-hyperbolic-nonsofic
kind: claim
title: "There is a compact 3-manifold with torus boundary such that coning off the tori gives an aspherical space with a hyperbolic group that is not sofic, so not residually finite"
distinct_from:
  piecewise-hyperbolic-3-pseudomanifold-not-cubulable: that has a polyhedral metric of curvature at most -1 and groups that are not cubulable, but it is not known whether they are residually finite; here the group is not even sofic, but no metric is given
  closed-aspherical-hyperbolic-nonsofic-manifolds: that is about closed manifolds of dimension at least 4; here the dimension is 3, where manifolds cannot do it and isolated cone points are needed
  fp-groups-as-aspherical-manifold-groups-mod-copies: that is about closed aspherical manifolds of dimension at least 4 over an arbitrary group, and their groups are not hyperbolic
---

*Coning off* a boundary torus of a 3-manifold means: glue in a cone over the torus. The result is a manifold except at the cone point. On the level of groups this kills both curves of the torus, where a solid torus would kill only one. A *closed 3-pseudomanifold* is a space that arises from a compact connected orientable 3-manifold by gluing a cone over each boundary component.

**Theorem.** Let `G` be a torsion-free hyperbolic group that is the group of a finite aspherical 2-complex. Then there is a compact connected orientable 3-manifold `M`, whose boundary consists of tori, such that the space `Q` obtained by coning off all boundary tori has these properties:

1. `Q` is aspherical;
2. `pi_1(Q)` is hyperbolic;
3. `G` is a retract of `pi_1(Q)`: there are homomorphisms `G -> pi_1(Q) -> G` with composition the identity. So `G` is a subgroup of `pi_1(Q)`.

Route: `aspherical-3-pseudomanifold-hyperbolic-nonsofic-pf`.

**Consequences.**

1. **There is a closed aspherical 3-pseudomanifold, with cones over tori as its only singular points, whose group is hyperbolic and not sofic. So it is not residually finite.** This uses the theorem of H. Sandhu and A. Thom (arXiv:2610.24836, a preprint). Compare with manifolds: if each boundary torus of the same `M` is filled with a solid torus, the group is always residually finite.
2. *A loop that no finite covering opens.* In this `M` there is a loop that is not in the normal closure of the boundary tori, but that lifts to closed loops in every finite covering of `M` in which each boundary torus is mapped homeomorphically to its image. There are infinitely many such coverings: `pi_1(Q)` maps onto the group of the cube complex `B` of the proof, which is infinite and residually finite.
3. *Hyperlinear groups.* If all closed aspherical 3-pseudomanifolds with hyperbolic group have hyperlinear groups, then every torsion-free hyperbolic group with a finite aspherical 2-complex is hyperlinear.
4. The groups in 1 do not act properly and cocompactly on a CAT(0) cube complex, although all singular points have links of genus 1.

Dimension 3 is the smallest possible. A finite connected 2-dimensional complex in which every edge lies in exactly two triangles is obtained from closed surfaces by identifying finitely many points. So its group is a free product of surface groups and a free group. Surface groups are residually finite, and free products of residually finite groups are residually finite (K. Gruenberg).

**What it does not do.**

- J. Manning and L. Ruffoni ask (*Incubulable hyperbolic 3-pseudomanifold groups*, arXiv:2601.02655, Question 6.1) whether *their* groups are residually finite. This stays open. Our spaces are others.
- Their spaces have metrics of negative curvature, locally CAT(-1). We do not know whether ours have one. For 2-complexes of curvature `<= -1`, such as the one of Sandhu and Thom, there is another construction that gives such a metric, but then the links need not be tori: `two-complexes-in-cat-minus-one-3-pseudomanifolds`. They also ask whether negatively curved 3-pseudomanifolds with links of small genus have cubulable groups; consequence 4 does not answer this, because of the missing metric.
- We say nothing on the number of tori, and nothing explicit: the complex of Sandhu and Thom is very large.

**What was known.** Consequence 1 has three parts: aspherical, hyperbolic, not sofic. Any two of them together were known, or follow at once from older work and the theorem of Sandhu and Thom.

- *Without "aspherical":* I. Aitchison (*All finitely presentable groups from link complements and Kleinian groups*, arXiv:1008.1311, 2010) proved that *every* finitely presented group arises from a compact orientable 3-manifold with torus boundary by coning off all tori, and `M` can even be taken with hyperbolic interior. For the groups `G` of the theorem these spaces are never aspherical: a closed orientable 3-pseudomanifold has `H_3 = Z`, but `H_3(G) = 0`.
- *Without "hyperbolic":* K. Jankiewicz and K. Schreve (*Embedding complexes into pseudomanifolds*, arXiv:2605.02887, Theorem 1.3) proved that every finite aspherical 2-complex is a retract of a closed aspherical 3-pseudomanifold. They note that the group can have unsolvable word problem; then it is not residually finite. They do not control whether the group is hyperbolic.
- *Without "not sofic":* K. Fujiwara and J. Manning (*CAT(0) and CAT(-1) fillings of hyperbolic manifolds*, arXiv:0901.0056) coned off the tori of cusped hyperbolic 3-manifolds and found metrics of negative curvature if all closed geodesics on the tori are longer than `2 pi`.

The thickening of the 2-complex is from J. Manning and L. Ruffoni (arXiv:2601.02655) and from Jankiewicz and Schreve. The splitting of the cone points is from Manning and Ruffoni. The closing construction that keeps the group hyperbolic is from G. Avramidi, B. Okun and K. Schreve (arXiv:2301.06112), there for manifolds. The first torsion-free hyperbolic group that is not residually finite is OpenAI's; Sandhu and Thom build on it. The proof here puts these together. New, as far as we know, is only the statement that all three can be had at once.

**Status** (2026-12-16): read in full by one AI referee, who did not write it. First verdict: "gap". The theorem and the consequences were right, but the paragraph "Retraction" in Lemma 2 did not hold as written. The referee proposed a text that closes the gap, and nine smaller changes. The author made all of them. The same referee compared the new version with the old one: "correct". As the text that closes the gap is the referee's own, a second AI agent then read Lemma 2 and the proof that such coverings exist, without knowing the reports: "correct", with three small clarifications, which are made and have not been reread. The cited theorems were taken as stated. No human expert has reviewed it, and it is not formalized.

**Searched** on 2026-12-16: this graph (index of titles), the list of OpenAI's manuscripts, and the web by four searches (3-pseudomanifolds with hyperbolic groups that are not residually finite; thickening of 2-complexes to 3-pseudomanifolds; finitely presented groups from coned tori; aspherical 3-pseudomanifolds with hyperbolic groups). The referee made four more web searches; one of them led to the paper of Fujiwara and Manning. We found no earlier statement of consequence 1. MathSciNet was not searched.

## Attempts

**A metric of negative curvature.** Done in another way since 2026-12-16, without keeping the metric of the complex and without torus links: `two-complexes-in-cat-minus-one-3-pseudomanifolds`. What follows is the first plan, which keeps the metric (not carried out, not checked). Let `K` be a complex of hyperbolic triangles that is locally CAT(-1). One can try to thicken it with its metric. Suppose that every edge lies in at least two triangles, and choose a cyclic order of the triangles at each edge. This gives a closed surface `F`, made of two copies of each triangle, and a map from `F` to `K`. Each cone angle of `F` is the length of a closed walk without backtracking in a link of `K`, so it is at least `2 pi`. Glue `F x [0, r]`, with the metric `ds^2 + cosh^2(s) g_F`, to `K` along `F x 0`. The result is locally CAT(-1) at the vertices of `K` exactly if all these walks satisfy: (*) two points with distance at least `pi` along the walk have distance at least `pi` in the link. The condition on the cone angles alone is not enough, and (*) cannot always be reached by a choice of the cyclic orders: it fails for all of them if a link is the graph `K_{3,3}` with edges of length `pi/2`. (The referee found this; the first version of this plan had missed it.) For the complex of Sandhu and Thom we have not decided whether (*) can be reached. At one of its three vertices the link consists of complete bipartite graphs with edges of length `pi/2` and with an even number of vertices on each side; there (*) says that the ribbon surface of the link closes up to a surface divided into quadrilaterals, and complete bipartite graphs with even sides have such embeddings (G. Ringel, 1965). But the cyclic orders have to serve the other two vertices at the same time. So the first thing that is missing is a complex `K` with (*) whose group is not sofic, or another thickening. The second is a closed space to put it into: one has to join this metric to the one of the strict hyperbolization near a vertex, over a long neck. For this one needs hyperbolized cubes with large balls around the vertices, and a path of metrics on `F` with bounded curvature.
