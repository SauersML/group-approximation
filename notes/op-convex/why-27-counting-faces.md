# Why 27? Counting the faces of symmetric bodies

Take a cube and count everything on its surface: 8 corners, 12 edges, 6 sides. Add 1 for the cube itself. The sum is 27, which is 3 · 3 · 3.

Now an octahedron: 6 corners, 12 edges, 8 sides, and 1 for the body. Again 27.

A square has 4 corners, 4 sides and itself, so 9 = 3 · 3. A segment has two ends and itself: 3.

In 1989 Gil Kalai asked whether this is a law. All bodies here have flat sides and no dents (they are *convex*). Such a body is *symmetric about its centre* if for each of its points the *opposite* point, straight through the centre and equally far beyond, also belongs to it. We call corners, edges, sides and the body itself all "faces". Kalai's conjecture says: **a body that is symmetric about its centre has, in dimension d, at least 3 · 3 · … · 3 (d times) faces.**

The conjecture is proved up to dimension 4 (Raman Sanyal, Axel Werner and Günter Ziegler, 2009) and for several families of bodies. In general it is open.

## Why it is true for solids

![Two ends and a belt](../../research/artifacts/op-convex/two_ends_and_a_belt.svg)

*The faces of three solids, sorted into two ends and a belt. One can start from a side, a corner or an edge. The proof below starts from an edge, as in the third solid.*

Take any edge of the solid, and the opposite edge.

**One end: at least nine faces.** There is the edge itself, its two corners, and the two sides that share it. In each of these two sides another edge starts at each of the two corners. That makes 1 + 2 + 2 + 4 = 9. Each of the nine touches our edge, and none touches the opposite edge. For each lies in a side that contains our edge. If this side also touched the opposite edge, it would contain two opposite points, and so the centre, which lies inside the solid.

**The other end: nine more,** by symmetry.

**The belt: at least nine again.** Look at the solid from very far away, along the line that joins the middles of the two edges. The two edges lie exactly behind each other, and you see an outline, a flat polygon that is symmetric about its centre. So it has at least four corners and four sides. Each of them comes from a face of its own: everything that you see there, from front to back. With the solid itself that is nine.

Why were these nine not counted before? If such a face touches our edge in some point, then exactly behind this point there is a point of the opposite edge, and it belongs to the same face. So a face in the belt touches both edges or neither, and the faces in the two ends touch only one.

Nine, nine and nine: 27.

## Four dimensions

Dimension 4 cannot be drawn, but it can be counted. Its bodies have solids as their outermost pieces, as a solid has flat sides. The same count, starting from a suitable face, gives 27 + 27 + 27 = 81. It can fail only if all pieces are tetrahedra or double pyramids over triangles, put together in a special way. A short argument with even and odd numbers shows that no symmetric body with fewer than 81 faces is built like this.

One can also say which bodies have exactly 81 faces. Up to stretching and shearing there are four: the 4-dimensional cube, the counterpart of the octahedron, and two bodies built from a cube or an octahedron by adding one direction (a double pyramid over the cube, and a prism over the octahedron).

## What a mirror does

Suppose that the body has a mirror: one half is the mirror image of the other. Then the highest face above the mirror is itself symmetric about its centre, and the count works again if the law is known one dimension lower. So **a mirror is worth one dimension**, and a counterexample in the lowest possible dimension, if there is one, has no mirror at all.

## With the same mirrors, the regular body has the fewest faces

![Hexagon, cube and 24-cell](../../research/artifacts/op-convex/regular_bodies.svg)

With many mirrors one can say more. In space, the mirrors of a cube or an icosahedron meet in lines through the centre (in the plane, the mirrors are such lines themselves). Every body with these mirrors has a face whose centre lies on this line, on each of the two sides of the centre. So a body needs at least one face for each such half-line, and 1 more for the body itself. A regular body, like the hexagon, the cube or the 24-cell (a regular body in dimension 4 whose pieces are 24 octahedra), has exactly these. So **among all bodies that have the mirrors of a regular body, the regular one and its dual have the fewest faces.** For the mirrors of the hexagon the number is 13. For those of the icosahedron it is 63, and for those of the 24-cell it is 241.

(The *dual* of a body has a corner for each of its sides and a side for each of its corners. The dual of the cube is the octahedron.)

## What is not known

For dimension 5 there are two recent manuscripts with proofs, one by Kenta Kitamura and one by Peiwei Wu and Qian Peng; we have not examined them. From dimension 6 on the law is open. Wu and Peng also announce that there are always more than 2.14 · 2.14 · … · 2.14 (d times) faces, in every dimension ([their paper](https://doi.org/10.5281/zenodo.25229470)). The count with two ends and a belt fails if there are too few faces near every corner and every edge. Then the belt must be richer than the outline shows, and we do not know how to prove that.

## Where this comes from

- The sorting into two ends and a belt is due to Raman Sanyal and Martin Winter ([arXiv 2308.02909](https://arxiv.org/abs/2308.02909)), who used it for bodies with as many perpendicular mirrors as dimensions. For solids, a count with a side in place of an edge is in the paper of Sanyal, Werner and Ziegler ([arXiv 0708.3661](https://arxiv.org/abs/0708.3661)).
- Full statements and proofs: [up to dimension 4](../../research/op-kalai-up-to-dimension-four.md), [which bodies have exactly 3^d faces](../../research/op-kalai-equality-up-to-dimension-four.md), [what a mirror is worth](../../research/op-kalai-a-mirror-is-worth-a-dimension.md), [fewest faces with given mirrors](../../research/op-fewest-faces-with-given-mirrors.md), and [the conjecture with everything that is known](../../research/op-kalai-three-to-the-d-conjecture.md).
- The proofs on these pages were written by an AI, and each was read by another AI that saw only the statement and the proof. No human expert has checked them yet.
