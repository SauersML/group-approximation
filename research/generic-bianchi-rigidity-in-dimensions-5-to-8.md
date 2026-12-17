---
rg: 2
id: generic-bianchi-rigidity-in-dimensions-5-to-8
kind: claim
artifacts: []
title: "In dimensions 6, 7 and 8 the second Bianchi identity of a generic metric stays true only under the obvious change of frame and connection, and in dimension 5 this fails only at a small set of points"
distinct_from:
  curvature-tensor-identifies-closed-manifolds: that is the theorem on closed manifolds; this is the linear algebra it needs in dimensions 5 to 8.
---
**In plain words.** The derivative of the curvature of a space obeys a law, the second Bianchi identity. Suppose somebody shows us the curvature of a space, but reads the directions of travel wrongly, by some linear map `E`, and turns the frames on the way, by some rule `X`. When does the law still hold? For most curvature tensors only if `E` is a multiple of the identity and nothing is turned. This page says how rare the exceptions are.

Let `V = R^n`. For a curvature tensor `R` and a possible derivative `S` of it (an element of `ker β`, where `β` is the cyclic sum in the second Bianchi identity) look at the linear system

    β( v -> S(Ev) - X(v)·R ) = 0,      E in End(V),  X : V -> so(V) linear.

It always has the solution `E = 1`, `X = 0`.

**Theorem.** *(a) For `n = 6, 7, 8` the pairs `(R,S)` for which there are other solutions than the multiples of `(1,0)` form a closed cone of codimension larger than `n`. (b) For `n = 5` the pairs with a solution `(E,X) ≠ 0` for which `E` has rank at most `r` form a closed cone of codimension at least `6 - r`, for `r = 0, ..., 4`.*

So for `n = 6, 7, 8` a generic metric on a closed manifold has only the obvious solutions at every point. For `n = 5` the exceptional points form a set of dimension at most 3, and those with a solution of rank at most `r` a set of dimension at most `r - 1`.

From dimension 9 on the same is proved in `curvature-tensor-identifies-closed-manifolds-proof`, Section 6, from dimension 10 on without a computer. In dimension 4 there are 20 equations for 40 unknowns, and the statement is false.

Proof: `generic-bianchi-rigidity-in-dimensions-5-to-8-proof`.

## Status

Proved by us, with the help of a computer: the last steps are ranks of matrices with integer entries, computed exactly modulo a prime. One independent reader (an AI, not a human expert) read the text and both programs and called them correct before they ran. The reader had found all ranks but those for `E = 0` in the dimensions 5 and 6 before, with a program of their own, and the numbers agree. For `E = 0` in the dimensions 5 and 6 there is one program.
We have not searched for this lemma by itself.
