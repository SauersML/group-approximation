---
rg: 2
id: op-kalai-equality-up-to-dimension-four
kind: claim
title: In dimensions up to 4 only the Hanner polytopes have exactly 3^d faces
---
**Statement.** Let `P = -P` be a convex polytope with interior points in `R^d`, `1 <= d <= 4`, with exactly `3^d` nonempty faces, itself counted. Then `P` is a linear image of a Hanner polytope:

| `d` | the bodies with exactly `3^d` faces, up to linear maps |
|---|---|
| 1 | segment |
| 2 | square |
| 3 | cube, octahedron |
| 4 | cube, cross-polytope, prism over the octahedron, double pyramid over the 3-dimensional cube |

(Hanner polytopes are the bodies that arise from segments by products and polar bodies. The table contains all of them for `d <= 4`.)

**The idea.** The bound `3^d` comes from three disjoint families of faces: two ends and a belt ([[op-kalai-up-to-dimension-four]]). If a body has exactly `3^d` faces, then nothing may be left over in any of the three. This is a strong condition.

*In the belt:* every face that meets both or neither of `F` and `-F` is seen when one looks along the line through the centres of `F` and `-F`. What one sees is a body of one dimension less with exactly `3^{d-1}` faces, so a cube or an octahedron.

*At the ends:* an end `p` of the edge `F = [p,q]` is joined by edges only to the vertices that the faces around `F` force, and possibly to `-q`.

So the body can be read off from what one sees, together with four points `p, q, -p, -q`. In dimension 4 there are four cases: one sees a cube or an octahedron, and `p` and `-q`, which are seen at the same place, are joined by an edge or not. One case is impossible, and the other three are the cross-polytope, the prism over the octahedron and the double pyramid over the cube. The 4-dimensional cube is the polar body of the cross-polytope.

**What is proved, cited, open.** Proved here, in [[op-kalai-equality-up-to-dimension-four-proof]], with the count and one paragraph of [[op-kalai-up-to-dimension-four-proof]]. Open: whether Hanner polytopes are the only bodies with `3^d` faces for `d >= 5`, even for those `P` for which the bound is known, for instance with one mirror and `d = 5`.

**Earlier results.** That Hanner polytopes are the only minimizers is part of the general belief about Kalai's conjecture. In every dimension it is proved for `d` perpendicular mirrors and, up to combinatorial equivalence, for locally anti-blocking polytopes (Sanyal–Winter, https://arxiv.org/abs/2308.02909). The bound itself for `d <= 4` is due to Sanyal, Werner and Ziegler (https://arxiv.org/abs/0708.3661); they list the numbers of faces of the four Hanner polytopes in dimension 4 and do not discuss whether there are other bodies with 81 faces.

**Searched (2026-12-16):** the two papers above and the web with one search for the case of equality in dimension 4. We found no earlier answer. A preprint of November 2026 with the title *Central hyperplane sections of Hanner polytopes and Kalai's 3^d conjecture* discusses equality and could not be opened.
