---
rg: 2
id: op-kalai-up-to-dimension-four
kind: claim
title: Kalai's 3^d conjecture in dimensions up to 4, with a proof by hand from two ends and a belt
artifacts: [research/artifacts/op-convex/two_ends_and_a_belt.svg]
---
**Statement.** A centrally symmetric convex polytope of dimension `d <= 4` has at least `3^d` nonempty faces, itself counted.

This is a theorem of Sanyal, Werner and Ziegler (https://arxiv.org/abs/0708.3661, Theorem 1.1; Discrete Comput. Geom. 41, 2009). Only the proof here is different. Theirs uses Stanley's theorem on simplicial centrally symmetric polytopes and an inequality for flag numbers. The proof here, [[op-kalai-up-to-dimension-four-proof]], counts by hand and uses neither.

**The idea.** Choose a vertex or an edge `F` of the body `P`. Three families of faces are disjoint: those that meet `F` but not `-F`, those that meet `-F` but not `F`, and those that one sees when looking along the line through the centres of `F` and `-F`. The third family has at least `3^{d-1}` members, because what one sees is a centrally symmetric body of dimension `d-1`. So it is enough that the first has `3^{d-1}` members too.

*Dimension 3.* Take any edge. It has 3 faces (itself and its ends) and lies in 3 proper faces (itself and two facets). That gives `3·3 = 9` faces at this end, and `9 + 9 + 9 = 27`.

*Dimension 4.* If an edge lies in at least four facets, it gives `3·9 = 27`, and we are done. The same holds in the polar body. So in the remaining bodies every edge lies in exactly three facets and every 2-dimensional face is a triangle. If a facet has at least 12 edges, we are done as well. So all facets are tetrahedra or double pyramids over triangles. Then the numbers of faces are determined by two numbers, and a body with at most 80 faces has exactly 10 vertices and 10 facets. But then two of its vertices `x, y` would have to satisfy `3 + 2 = 5`, where the numbers count the facets that contain `x` and `y`, and `x` and `-y`; and the second number can only be 0, 1 or 3.

**What is proved, cited, open.** Proved: the statement, from standard facts on polytopes. Nothing in the statement is ours. The bodies with exactly `3^d` faces are determined in [[op-kalai-equality-up-to-dimension-four]]. Open: dimension 5 and higher ([[op-kalai-three-to-the-d-conjecture]]; for `d = 5` there is a manuscript, see there). With this proof, the results of [[op-kalai-a-mirror-is-worth-a-dimension]] for `d - 4` perpendicular mirrors do not need a cited theorem.

**Searched (2026-12-16):** in the paper of Sanyal, Werner and Ziegler we looked for this argument. For `d = 3` they use a facet that is not a triangle, and Stanley's theorem if all facets are triangles; they remark that the count with a facet does not extend to dimension 4. One web search for an elementary proof of the case `d = 4` found none.

## Attempts

1. **Dimension 5 in the same way.** Let `P` be a body of dimension 5 with fewer than 243 faces. The same count shows: every 3-dimensional face has at most 11 edges, every edge figure too, every facet has at most 80 faces, and every vertex lies in at most 80 proper faces. *Where it breaks:* nothing forces the 2-dimensional faces to be triangles, since a 2-dimensional face and its dual face need not have a centre, and then the third family is not controlled. So there are many possible facets. *What would revive it:* a lower bound for the third family (the faces that meet both or neither of `F, -F`) for a 2-dimensional face `F` without a centre.
