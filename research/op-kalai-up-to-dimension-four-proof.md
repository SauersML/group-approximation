---
rg: 2
id: op-kalai-up-to-dimension-four-proof
kind: route
title: An edge or a vertex with enough faces settles the bound; the bodies without one have ten vertices and ten facets, and parity excludes them
target: op-kalai-up-to-dimension-four
requires: []
---
**Notation.** We move the centre to 0 and work in the space spanned by the body. So `P ⊂ R^d` is a polytope with interior points and `P = -P`. Faces are nonempty and `P` is a face of itself; `f(P)` is their number. A proper face never contains two points `x` and `-x`, since otherwise it would contain the interior point 0. In particular a vertex and its opposite never lie in a common facet. The polar body `P°` is again centrally symmetric, its face lattice is that of `P` upside down, and `f(P°) = f(P)`.

## 1. The count

**Complements.** *Let `A ⊆ F ⊆ B` be faces of `P`. Then there is a face `G` with `G ∩ F = A` such that `B` is the smallest face containing `G` and `F`.* Take a largest face `G` with `A ⊆ G ⊆ B` and `G ∩ F = A`. Let `H` be the smallest face that contains `G` and `F`. If `H ≠ B`, then there is a face `G'` of `B` that contains `G`, has one dimension more and does not lie in `H`. Then `G' ∩ H = G`, so `G' ∩ F = G ∩ F = A`, against the choice of `G`.

**Lemma 1.** *Let `F` be a vertex or an edge of `P`, `F ≠ P`, and let `q` be the number of proper faces that contain `F`, with `F` itself counted. Let `c` be the midpoint of `F` (`c = F` for a vertex), and let `P'` be the image of `P` under the projection along the line `Rc`. Then*

    f(P) >= 2·f(F)·q + f(P').

*Proof.* The point `c` is not 0, since it lies in a proper face. The face `F` is symmetric about `c`. So `P'` is a centrally symmetric polytope of dimension `d-1`. We find three disjoint families of faces.

*First family: faces that meet `F` and not `-F`.* Let `A` be a face of `F` and `B` a proper face that contains `F`. Take `G` as above. The pair `(A,B)` is determined by `G`, so we get `f(F)·q` different faces `G`. They meet `F`. If `G` contained a point `x` of `-F`, then `B` would contain `x` and `-x`, which is impossible.

*Second family:* the images of the first under `x -> -x`. They meet `-F` and not `F`.

*Third family: the faces seen in the projection.* For a face `K` of `P'` let `G` be the set of the points of `P` that are mapped into `K`. This is a face of `P`, and different `K` give different `G`. We show that `G` meets both of `F, -F` or neither. This is clear for `G = P`. Otherwise `G` is the set where a linear function `y ≠ 0` with `y(c) = 0` takes its largest value `h` on `P`. If `x` is in `G ∩ F`, then `2c - x` is in `F`, so `x - 2c` is in `-F`, and `y(x - 2c) = y(x) = h`. So `x - 2c` is in `G ∩ (-F)`. The same argument with `-c` works in the other direction. ∎

**Dimensions 0 to 3.** A point has 1 face, a segment 3. A centrally symmetric polygon has at least 4 vertices, so at least 9 faces. Let `d = 3` and let `F` be an edge. Then `f(F) = 3` and `q = 3` (the edge and two facets), and `P'` is a centrally symmetric polygon. So `f(P) >= 2·9 + 9 = 27`.

## 2. Dimension 4: the remaining bodies

Let `d = 4` and suppose that `f(P) <= 80`. By dimension 3, `f(P') >= 27`. So by Lemma 1

    f(F)·q <= 26   for every vertex and every edge F of P, and also of P°.      (1)

*Edges.* If an edge lies in `s` facets, then the faces that contain it are the edge, `s` faces of dimension 2 and `s` facets. So `q = 2s + 1`, and (1) gives `3(2s+1) <= 26`, that is, `s <= 3`. As `s >= 3` always, every edge of `P` lies in exactly three facets. The same for `P°` says that every 2-dimensional face of `P` is a triangle. (2)

*Facets.* For a vertex `F` of `P°` the number `q` is the number of faces of the corresponding facet of `P`. A 3-dimensional polytope with `e` edges has `2e + 3` faces, by Euler's formula. So (1) gives `e <= 11` for every facet of `P`. By (2) the facets of `P` have only triangles as faces, so a facet with `n` vertices has `3n - 6` edges. So `n <= 5`: *every facet of `P` is a tetrahedron or a double pyramid over a triangle* (the only polytope with 5 vertices and only triangles). (3)

*Vertices.* The statements (2) and (3) hold for `P°` as well. So the vertex figure of each vertex of `P` is the polar of a tetrahedron or of a double pyramid over a triangle, that is, a tetrahedron or a prism over a triangle. We say that the vertex has type 4 or type 5. A vertex of type 4 lies in 4 edges and 4 facets, a vertex of type 5 lies in 6 edges and 5 facets. (4)

*Numbers.* Let `n_4, n_5` be the numbers of vertices of type 4 and 5, and `m_4, m_5` the numbers of tetrahedra and double pyramids. Let `f_i` be the number of `i`-dimensional faces. Then

    f_0 = n_4 + n_5,   f_1 = 2n_4 + 3n_5,   f_2 = 2m_4 + 3m_5,   f_3 = m_4 + m_5.

(A tetrahedron has 4 triangles, a double pyramid has 6, and each triangle lies in two facets.) Counting the pairs of a vertex and a facet that contains it gives `4n_4 + 5n_5 = 4m_4 + 5m_5`. Euler's formula `f_0 - f_1 + f_2 - f_3 = 0` gives `n_4 + 2n_5 = m_4 + 2m_5`. The two equations have only the solution `m_4 = n_4`, `m_5 = n_5`. So `f_3 = f_0`, `f_2 = f_1`, and

    f(P) = 1 + 2f_0 + 2f_1 = 1 + 6n_4 + 8n_5 = 1 + 6f_0 + 2n_5.                (5)

## 3. Dimension 4: the contradiction

*There are at least six vertices of type 5.* First suppose that there is no double pyramid. Then `m_5 = n_5 = 0`. A vertex `v` has four neighbours, and the four facets at `v` are the tetrahedra spanned by `v` and three of its neighbours. So the four neighbours are adjacent to each other and to `v`, and have no further neighbours. As the graph of a polytope is connected, `P` has five vertices. But the number of vertices of `P` is even. So there is a double pyramid `B`. Each of the three vertices on the equator of `B` lies in four edges of `B`. So its vertex figure has a quadrilateral face, and it has type 5. No two of the three are opposite, since they lie in a common facet. So together with their opposites they are six vertices of type 5.

*There are exactly ten vertices.* By (5) and `n_5 >= 6`, from `f(P) <= 80` we get `6f_0 <= 79 - 12 = 67`, so `f_0 <= 11`. The number `f_0` is even. The vertices span `R^4`, so `f_0 >= 8`. If `f_0 = 8`, then `P` is the convex hull of `±v_1, …, ±v_4` with linearly independent `v_i`, and each of its edges lies in four facets, against (2). So `f_0 = 10`, and also `f_3 = 10`.

*The end.* Let `x` and `y` be two vertices on the equator of the double pyramid `B`. They have type 5. So `x` lies in five facets and `-x` in five other facets, and these are all ten. The same holds for `y`. So each of the five facets that contain `x` contains exactly one of `y` and `-y`. The segment from `x` to `y` is an edge of `B`, so exactly three facets contain `x` and `y`, by (2). So exactly two facets contain `x` and `-y`. Their intersection is a face of dimension at most 2 that contains the two different points `x` and `-y`. So it is a segment or a triangle with `x` and `-y` among its vertices. So the segment from `x` to `-y` is an edge of `P`, and by (2) it lies in three facets, not in two. This is a contradiction. So `f(P) >= 81`. ∎
