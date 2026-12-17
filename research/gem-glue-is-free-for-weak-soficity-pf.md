---
rg: 2
id: gem-glue-is-free-for-weak-soficity-pf
kind: route
title: The kernel meets no conjugate of a piece, so it acts freely on a tree and is free, and free kernels do no harm
target: gem-glue-is-free-for-weak-soficity
requires: [residually-solvable-by-weakly-sofic-is-weakly-sofic]
---

We use these facts. Subgroups and finite direct products of weakly sofic groups are weakly sofic. A group is weakly sofic if all its finitely generated subgroups are. An extension with residually solvable kernel and weakly sofic quotient is weakly sofic
(`residually-solvable-by-weakly-sofic-is-weakly-sofic`). An extension with weakly sofic kernel and residually finite quotient is weakly sofic (Glebsky, Rev. Mat. Iberoam. 39 (2023), 1097--1104).

**1.** If `G` is weakly sofic, take the identity of `G`. The vertex groups embed in `G`.

Conversely let `f: G -> W` be a homomorphism to a weakly sofic group that is injective on every `G_v`, and let `K` be its kernel. `G` acts on the Bass--Serre tree without inversions, and the stabilizers of the vertices are the conjugates `h G_v h^-1`. If `k = h a h^-1` with
`a in G_v` lies in `K`, then `f(a) = 1`, so `a = 1` and `k = 1`. So `K` acts freely on a tree, and `K` is free. A free group is residually solvable, because it is residually a finite `p`-group. `G/K` embeds in `W`, so it is weakly sofic. By the third fact `G` is weakly sofic.

The two special cases are graphs with one edge. For the HNN extension the only vertex group is `A`, so nothing is asked of the image of `t` except the relation.

**2.** Map `H` to `H x X` by `h -> (h, 1)` and `L x X` to `H x X` by the inclusion. The two maps agree on `L`, and both are injective. `H x X` is weakly sofic. Use 1.

**3.** Let `H = < U, g | g phi(u) g^-1 = u >`. This is an HNN extension of `U` with associated subgroups `V` and `U`, so `U` embeds in `H`, and `g V g^-1 = U`. Since `V <= U`, we get `U = g V g^-1 <= g U g^-1`. So the subgroups `g^n U g^-n`, `n >= 0`, form an increasing chain. Their union `M`
is normalized by `g` and `g^-1`, and by `U`, so it is the kernel of the map `H -> Z` with `U -> 0`, `g -> 1`. Every finitely generated subgroup of `M` lies in some `g^n U g^-n`, which is isomorphic to `U`. So `M` is weakly sofic. `H/M = Z` is residually finite, so `H` is weakly sofic.
`S` is the amalgam of `H` and `V x <x>` along `V`. By 2 with `L = V` it is weakly sofic.

Let `u in U` be outside `V`. In the amalgam, `u` lies in `H` but not in `V`, and `x` lies in `V x <x>` but not in `V`. So `x u x^-1 u^-1` is a reduced word of length 4, and it is not `1`. In a finite quotient of `S` the images of `V` and `U` are conjugate, so they have equally many elements. The first lies in the second, so they
are equal, and the image of `x` commutes with both. []

**Remark.** If `U` is sofic, then `H x X` with `X` sofic is in the class `S` of `closure-weakly-sofic-class-permanence`. Then the third fact is used only for a quotient in that class, where its proof needs no theorem on finite simple groups. For an arbitrary weakly sofic `U` it uses the theorem of Nikolov and Segal.
