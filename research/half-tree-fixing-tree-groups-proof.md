---
rg: 2
id: half-tree-fixing-tree-groups-proof
kind: route
title: Any half-tree can be moved into any other, so one element fixing a half-tree makes the boundary action micro-supported
target: half-tree-fixing-tree-groups-have-fixed-price-one
requires:
  - micro-supported-groups-have-fixed-price-one
---

For a half-tree `H` let `H^c` be the complementary half-tree and `∂H ⊆ ∂T` its set of ends. The sets `∂H` form a basis of
the usual Hausdorff topology of `∂T`. For hyperbolic `h`, let `L_h` be its axis and `h^+`, `h^-` its attracting and
repelling ends.

**(a) Every edge lies on an axis.** The union of the axes of hyperbolic elements of `G` is nonempty, `G`-invariant and
connected (if `L_g` and `L_h` are disjoint, the axis of `gh` meets both). It is a subtree, so it is `T` by minimality.

**(b) If `h^- ∉ ∂H_1` and `h^+ ∈ ∂H_2`, then `h^n H_1 ⊆ H_2` for all large `n`.** Let `π` be the nearest-point projection
of `T` to `L_h`; it commutes with `h`. Let `e` be the edge defining `H_2`.
- `L_h ∩ H_1` is convex, and so is its complement in `L_h`. Since `h^- ∉ ∂H_1`, it is empty or a ray to `h^+`. If it is a
  ray, then `π(H_1)` is that ray, because the edge defining `H_1` lies on `L_h`. If it is empty, then `π(H_1)` is one
  vertex. In both cases `π(h^n H_1) = h^n π(H_1)` moves off to `h^+` as `n → ∞`.
- So for large `n`, `π(h^n H_1)` contains no projection of an endpoint of `e`, and it lies in `H_2`, because
  `L_h ∩ H_2` contains a ray to `h^+`.
- Then `e` is not an edge of the subtree `h^n H_1`, nor of the path from `h^n H_1` to a vertex `v` of `π(h^n H_1)`, since
  all vertices of this path project into `π(h^n H_1)`. So `h^n H_1` and `v ∈ H_2` lie in the same component of `T` minus
  the interior of `e`, that is, `h^n H_1 ⊆ H_2`.

**(c) Every half-tree `H` has a hyperbolic `f ∈ G` with both ends in `∂H`.** By (a) there is a hyperbolic `h` whose axis
passes through the edge defining `H`. Replacing `h` by its inverse, `h^+ ∈ ∂H` and `h^- ∉ ∂H`. By general type there is a
hyperbolic `k` neither of whose ends is `h^-`. (Of two hyperbolic elements with disjoint pairs of ends, at least one
avoids `h^-`.) Then `h^m k h^(-m)` has ends `h^m k^+` and `h^m k^-`, which converge to `h^+` as `m → ∞`. Take `m` large.

**(d) For any half-trees `H_1, H_2` there is `γ ∈ G` with `γ H_1 ⊆ H_2`.** By (c) choose a hyperbolic `f` with both ends
in `∂H_1^c`, and a hyperbolic `k` with both ends in `∂H_2`. Replacing `f` by its inverse if necessary, `f^+ ≠ k^-`. Choose
a half-tree `H_3` defined by an edge of `L_f` far towards `f^+`, with `f^+ ∈ ∂H_3` and `k^- ∉ ∂H_3`. By (b),
`f^n H_1 ⊆ H_3` for large `n`, since `f^- ∉ ∂H_1`. By (b) again, `k^m H_3 ⊆ H_2` for large `m`. Take `γ = k^m f^n`.

**(e) `G` acts faithfully on `∂T`.** Let `z ∈ G` fix every end. Let `h` be hyperbolic. Then `z` preserves `L_h` and fixes
both of its ends, so it acts on `L_h` as a translation. If the translation were nontrivial, `z` would be hyperbolic and
would fix only the two ends of `L_h`. But `z` fixes every end, and `∂T` has at least four. So `z` fixes `L_h` pointwise.
By (a), `z` fixes `T`, so `z = 1`.

**(f) Conclusion.** Let `g ≠ 1` fix the half-tree `H_1` pointwise. Let `U ⊆ ∂T` be nonempty and open, and choose a
half-tree `H` with `∂H ⊆ U`. By (d) there is `γ` with `γ H_1^c ⊆ H`. Then `γ g γ^(-1)` fixes `γ H_1` pointwise, so it
fixes every vertex outside `γ H_1^c`, hence every vertex of `H^c`, hence every end outside `∂H`. It is nontrivial, and by
(e) it acts nontrivially on `∂T`. So `G_U ≠ 1`. `∂T` is nonempty and Hausdorff, and the action on it is faithful by (e).
`micro-supported-groups-have-fixed-price-one` applies.

**Contrapositive.** Suppose `g ≠ 1` is trivial on a nonempty open subset of `∂T`. We show that `g` fixes a half-tree
pointwise, so that `G` has fixed price one by (f).
- `g` fixes every end in some `∂H`. By (c) there is an axis `L ⊆ H`. Take two edges of `L` on
  different sides of the point of `L` nearest to the edge defining `H`. Their half-trees pointing away from each other are
  disjoint and lie in `H`, and by (c) each has at least two ends. So `∂H` has at least
  four ends.
- As in (e), `g` fixes pointwise every axis contained in `H`: it translates the axis, and a nontrivial translation would
  leave only two fixed ends.
- Let `e_0` be an edge of `L`, and let `H' ⊆ H` be the half-tree of `e_0` that does not contain the edge defining `H`.
  Let `e'` be an edge of `H'`. If `e' ⊆ L`, it is fixed. If not, `L` lies on one side of `e'`, the side of `e_0`. The
  other half-tree of `e'` lies in `H'`, and by (c) it contains an axis `L'`. The path from `L'` to `L` crosses `e'`, and
  its two endpoints lie on lines that `g` fixes pointwise. So `g` fixes the path and `e'`.
- Hence `g` fixes `H'` pointwise.

**Amalgams.** Let `G = A *_C B` with `[A:C] ≥ 3`, `[B:C] ≥ 2`, acting on its Bass--Serre tree `T`. There is one orbit of
edges, and every vertex has degree at least two.
- *Minimal.* A nonempty invariant subtree that contains an edge contains all edges. If it were a single vertex, `G` would
  fix a vertex, but `A ≠ C ≠ B` excludes this.
- *No fixed end.* If `G` fixed an end, then `A` would fix the edge at its vertex that points to this end. But `A` permutes
  the `[A:C] ≥ 3` edges there transitively.
- *General type.* `T` is not a line, since it has a vertex of degree at least three. The product of an element of
  `A \ C` and one of `B \ C` is hyperbolic. A minimal action with a hyperbolic element, no fixed end and no invariant line
  has two hyperbolic elements with disjoint pairs of ends.

The kernel of the action is the largest normal subgroup of `G` contained in `C`, so it is trivial by assumption. ∎
