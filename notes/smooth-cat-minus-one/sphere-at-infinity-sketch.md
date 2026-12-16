# The 3-sphere at infinity without the theorem of Lytchak, Nagano and Stadler: a sketch

**Status, 16 December 2026. This is a sketch, not a proof.** Written by an AI agent, read by nobody else. Step 4 is not written out and may fail. The hypothesis it would replace is B in `what-lean-assumes.md`.

Why another manifold is hard to find: the proof that there is no Riemannian metric needs a subgroup that fixes a point in every Hadamard manifold. Such a group does not act without a fixed point on a CAT(0) cube complex of finite dimension. So the easy proofs for right-angled tilings, where one crosses one wall after another, are not available for any example of this kind.

## The sketch
Let `X` be the universal cover, `o` a point, `d` the distance from `o`, `S_r` its spheres. `X` is a CAT(-1) complex of hyperbolic cells, and the link of every cell is a sphere. The proof is by induction on the dimension; the same is needed for balls in the links.

1. **Radial graphs.** Let `y` be a point and `r > d(y)`. By convexity of `d`, every geodesic from `y` crosses `S_r` at most once. So near `y`, `S_r` is an open piece of the link of `y`. Hence every `S_r` is a 3-manifold.
2. **One patch at a time.** Bodies with boundary `d = g`, where `g` is a function with small slope, can be changed inside one small ball after another. So no theorem about gluing homeomorphisms is needed. The projections along geodesics to `o` compose exactly.
3. **Passing a point `z`.** Let the boundary of the body move from the near side of `z` to the far side, inside a small ball around `z`. Before: a piece of a 3-sphere bounded by a bicollared 2-sphere, so a 3-disc by the generalized Schoenflies theorem of M. Brown (1960). After: by 1 the part of the link of `z` outside a ball around the direction to `o`, so a 3-disc by induction and the same theorem. So the new boundary is again a 3-sphere.
4. **The projection `S_r' -> S_r` is a uniform limit of homeomorphisms.** Vertices: finitely many, one small ball each, by 3. Edges and surfaces of the singular set, where the direction to `o` makes an angle at least `k` with them: near the stratum the metric is invariant under translations along it, so one passes a whole piece of it at once, with step 3 in the normal slices. Where the angle is smaller than `k`: move towards a point of the stratum itself; by convexity this is a homeomorphism, and its path is almost a geodesic. *To check:* this step. It is the first place where I expect trouble, in the passage between the two cases and near the ends of the strata.
5. **The limit.** The boundary at infinity is the inverse limit of the `S_r`. An inverse limit of 3-spheres along uniform limits of homeomorphisms is a 3-sphere (M. Brown, 1960).

The Poincare conjecture and the theorem on cell-like maps of 3-manifolds are not used.

## What to do first
Write out step 4 in full, for a surface of singular points first, then for an edge. Then have it read by somebody who has not seen this page.
