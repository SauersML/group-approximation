---
rg: 2
id: rota-baxter-operator-onto-the-derived-subgroup-proof
kind: route
title: "Keep only the letters of a word that run along a spanning tree of the lattice without periodic rays"
target: rota-baxter-operator-onto-the-derived-subgroup
requires: []
---
This is the proof of K. Muliarchyk ([note](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/20_124.pdf), December 2026), in our words. Let `F` be free on `a_1, ..., a_n`, `n ≥ 2`, and `H = F'`.

**It is enough to find `φ`.** If `φ : H → F` is a homomorphism and `D(h) = φ(h)h^-1`, then `D(h_1 h_2) = φ(h_1)φ(h_2)h_2^-1 h_1^-1 = D(h_1) h_1 D(h_2) h_1^-1`. If `D` is bijective and `B` is its inverse, put `h_1 = B(g)` and `h_2 = B(h)` and apply `B`. This gives `B(g)B(h) = B(g B(g) h B(g)^-1)`.

**A spanning tree.** Consider the lattice graph on `Z^n`, with the label `a_i` on the edge from `v` to `v + e_i` and `a_i^-1` in the other direction. A *ray* is an infinite path that starts at a vertex and does not repeat vertices.

*Lemma 1.* The lattice graph has a spanning tree `T` in which no ray has an eventually periodic sequence of labels.

*Proof.* For `n = 2` let `T` be the square spiral `p_0, p_1, p_2, ...` that starts at 0 with the steps east, north, two west, two south, three east, three north and so on. It visits every point exactly once. A ray in `T` is a forward tail of the spiral. Its labels have arbitrarily long constant pieces, but they are not eventually constant. So they are not eventually periodic.

For `n > 2` write the points as `(p_k, z)` with `z` in `Z^(n-2)`, and let `|z|` be the maximum of the absolute values of the coordinates of `z`. Give every point other than 0 a parent: `(p_(k+1), z)` if `|z| > k`; `(p_k, z')` if `0 < |z| ≤ k`, where `z'` arises from `z` by moving the first nonzero coordinate one step towards 0; and `(p_(k-1), 0)` if `z = 0` and `k > 0`. Going from parent to parent we reach 0: first `k` grows, then `z` becomes 0, then `k` falls. So the edges to the parents form a spanning tree `T`. It contains the ray `(p_k, 0)`, `k ≥ 0`. The points whose way to 0 meets this ray first in `(p_μ, 0)` have `μ = max(k, |z|)`, so there are only finitely many for each `μ`. Hence every ray of `T` has a forward tail of the spiral as a tail. ∎

**The homomorphism.** For a word in the `a_i` follow the path with these labels in the lattice graph from 0, and keep only the letters whose edge is in `T`. The product of the kept letters depends only on the element `x` of `F`, since in a pair of inverse neighbours both are kept or both are left out. Call it `Φ(x)`. Let `π : F → Z^n` be the abelianization. Then `Φ(x a_i)` is `Φ(x)a_i` if the edge from `π(x)` to `π(x) + e_i` is in `T`, and `Φ(x)` otherwise. The paths of elements of `H` are closed, so the restriction `φ` of `Φ` to `H` is a homomorphism.

***`D` is injective.*** Let `h ≠ 1` be in `H`. The path of its reduced word is closed, not empty, and never turns back at once. Such a path does not lie in a tree. So at least one letter is left out, and `φ(h)` is shorter than `h`. In particular `φ(h) ≠ h`. If `D(h_1) = D(h_2)`, then `φ(h_2^-1 h_1) = h_2^-1 h_1`, so `h_1 = h_2`.

***`D` is surjective.*** Let `g` be in `F` and `u(x) = g^-1 Φ(x)`, a map on the vertices of the Cayley tree of `F`. It maps every edge to a point or to an edge with the same label and direction.

*Lemma 2.* If such a map `u` fixes no vertex, there is a ray in the Cayley tree with periodic labels on which `u` maps no edge to a point.

*Proof.* Let `x` be a vertex for which the distance `δ` of `x` and `u(x)` is minimal, `δ ≥ 1`. `u` does not increase distances, so `u(x)` and `u²(x)` have distance at most `δ`, hence exactly `δ`. So `u` maps the segment from `x` to `u(x)` onto the segment from `u(x)` to `u²(x)` and preserves the labels. The two segments do not turn back where they meet. For `δ ≥ 2` the neighbour `y` of `x` on the first segment would otherwise have distance `δ - 2` from `u(y)`. For `δ = 1` the edge from `x` to `u(x)` would be mapped to the same edge in the other direction, which has the inverse label. The same holds for all `u^j(x)`. So the segments from `u^j(x)` to `u^(j+1)(x)` form a ray, and all have the same labels. ∎

Suppose that `u` fixes no vertex. All edges of the ray of Lemma 2 are kept by `Φ`. So `π` maps the ray to a path in `T`. It does not turn back at once, because its labels form a reduced sequence. A path in a tree that does not turn back repeats no vertex. So it is a ray in `T` with periodic labels, against Lemma 1.

So there is `x` with `Φ(x) = gx`. Let `t` in `F` be the product of the labels on the path in `T` from 0 to `π(x)`, and `h = x t^-1`. Then `h` is in `H`. The path of `t^-1` from `π(x)` runs back in `T` to 0, so all its letters are kept. Hence `φ(h) = Φ(x)t^-1 = g x t^-1 = gh`, that is, `D(h) = g`. This proves the theorem for finite rank.

**Infinite rank.** Let `F` be free on an infinite set `X`. Choose `a_1, a_2` in `X` and a total order on the other elements. For a finite subset `J` of `X` that contains `a_1, a_2` let `F_J` be the subgroup generated by `J`, and apply the construction to it, with `a_1, a_2` first and the others in the chosen order. Call the maps `Φ_J`, `φ_J`, `D_J`, `B_J`. For `J ⊆ K` the inclusion of `Z^J` in `Z^K` only inserts zeros into `z`. This changes neither `|z|` nor the choice of the first nonzero coordinate, so every point of `Z^J` has the same parent in both trees. Hence an edge between two points of `Z^J` is in the tree for `J` if and only if it is in the tree for `K`. So `Φ_K`, `φ_K` and `D_K` extend `Φ_J`, `φ_J` and `D_J`, and `B_K` extends `B_J` because `D_K` is injective. Any finite number of elements of `F` lie in one `F_J`. So the `φ_J` together give a homomorphism `φ : F' → F` for which `D` is bijective, and the image of its inverse `B` is the union of the `F_J'`, which is `F'`. ∎
