---
rg: 2
id: product-shift-full-groups-hyperlinear-iff-one-tape-proof
kind: route
title: "Two paradoxical factors contain 2V, and with one such factor periodic towers and prefix codes lead into V"
target: product-shift-full-groups-hyperlinear-iff-one-tape
requires: [product-full-groups-contain-two-tapes, minimal-integer-factor-is-locally-periodic, nekrashevych-symmetric-and-alternating-full-groups, thompson-v-is-sofic, sofic-implies-hyperlinear]
---

**0. The factors.** *`G_E` is minimal and effective.* From every vertex one can reach every other, so each orbit is dense. A path `z` has a nontrivial isotropy group only if it is eventually periodic. Since `E` is strongly connected and not a cycle, some vertex on every cycle has a second exit, so there are no isolated paths and every cylinder is uncountable. The eventually periodic paths are countably many, so the other paths are dense. *`G_E` has a properly infinite clopen set.* There is a vertex `v` with two different first return loops `a, b`, and neither is a prefix of the other.
Let `W` be the set of paths that start at `v`, and `f_0, f_1` the prefixing by `a` and by `b`. *`Z x X` is minimal and effective,* since a minimal homeomorphism of an infinite compact space has no periodic points.

So `G` is minimal and effective with a Cantor set of units (see step 4 of the route of `product-full-groups-contain-two-tapes`), and `A(G)` is simple. It is infinite: it contains the alternating groups of multisections of all degrees, because the orbits are infinite.

**1. `k >= 2`.** This is `product-full-groups-contain-two-tapes`.

**2. `k = 1`.** By the statement on one factor in the same claim, `A(G)` contains V. It remains to embed `[[G]]` locally in V.

*Removing the integer actions.* Apply `minimal-integer-factor-is-locally-periodic` to one integer factor, with `H` the product of all other factors. Then apply it to the groups `[[H x R_h]]`, with `R_h` as part of the new `H`, and so on. Local embeddings compose, and finite direct products cause no difficulty. Since `R_h x R_{h'}` is isomorphic to `R_{hh'}`, `[[G]]` embeds locally in finite direct products of groups `[[G_E x R_h]]`.

*`[[G_E x R_h]]` embeds in V.* For each vertex `v` choose a complete binary prefix code with one code word `c_e` for each edge `e` that starts at `v`. If there is only one such edge, `c_e` is the empty word. For an infinite path `z = e_1 e_2 ...` put `K(z) = c_{e_1} c_{e_2} ...`. Every infinite path meets infinitely often a vertex with at least two exits, since otherwise a tail of it would run around a cycle without exit, and `E` would be this cycle. So `K(z)` is an infinite binary word.
For each `v`, `K` is a homeomorphism from the set of paths that start at `v` to the space `C` of all infinite binary words: the edges of `z` can be read off from the word one after the other, every word occurs, and `K` is continuous on a compact space.

Choose a complete binary prefix code with one word `d_{v,j}` for each vertex `v` and `1 <= j <= h`. Let `K'(z,j) = d_{v,j} K(z)` for a path `z` that starts at `v`. This is a homeomorphism from the unit space of `G_E x R_h` to `C`. For finite paths `p`, `q` with the same end vertex, starting at `v` and `v'`, it carries the replacement `(pz,j) -> (qz,j')` to

    d_{v,j} c_p K(z) -> d_{v',j'} c_q K(z),     where c_p is the product of the code words of the edges of p.

Since `K(z)` runs through all of `C`, this is a prefix replacement on a cone. An element of `[[G_E x R_h]]` is a finite union of such replacements. By step 0, and since `R_h` has trivial isotropy, `G_E x R_h` is effective, so its full group acts faithfully on the units. So `K'` conjugates `[[G_E x R_h]]` into V.

*Finite products.* `V^m` embeds in V, by letting the factors act on `m` disjoint cones. So `[[G]]` embeds locally in V.

If V is hyperlinear, so is every group that embeds locally in V: for a finite set `F` that contains 1 compose the local embedding with a finite-dimensional almost representation of V that separates the image of `F` from 1 by a fixed amount. The same holds for sofic. The converse holds because `A(G)` contains V.

**3. `k = 0`.** The same reduction, applied to one integer factor after the other until none is left, leads to the groups `[[R_h]]`, which are finite symmetric groups.

**4. The corollary.** Groups that embed locally in finite groups are sofic, and sofic groups are hyperlinear. For `k = 1` use `thompson-v-is-sofic`. For `k >= 2` it is enough to exclude hyperlinearity. `A(G)` is a nontrivial group, and a hyperlinear group has an injective homomorphism to the unitary group of a tracial matrix ultraproduct, which is one of the `A/J`. QED
