---
rg: 2
id: self-similar-kazhdan-full-groups-proof
kind: route
title: "Rigid stabilizers of the two pieces are a branching pair"
target: self-similar-kazhdan-full-groups-not-hyperlinear
requires:
  - branching-kazhdan-pairs-are-not-hyperlinear
  - branching-kazhdan-pairs-are-not-mf
---

**Part 1.** `g G_U g^(-1) = G_(gU)`, and `G_U ≤ G_(U')` for `U ⊆ U'`. Put `A = G_U`, `D = G_W`. Elements with disjoint supports
commute, since the action is faithful.

- `x_i^(±1) W = W_i ⊆ U`, so `D^(x_i)` and `D^(x_i^-1)` are both `G_(W_i) ≤ A`. So `x_i in X`.
- `x_1` fixes `W_2` pointwise, so `x_1^(-1) x_2 W = W_2 ⊆ U`. In the same way `x_2^(-1) x_1 W = W_1 ⊆ U`. So
  `x_1^(-1) x_2 in X`.
- `y^(±1) U = U_1 ⊆ W`, so `y in Y`.

So `(A,D)` is a branching pair, and the two required claims apply.

**Part 2.** `F` is the group of homeomorphisms of `Z` given by compact open bisections with source and range `Z`. It acts
faithfully on `Z`. If `B` is a compact open bisection from a clopen set `V` onto a clopen set `V'` disjoint from `V`, then `B ∪ B^(-1)`
together with the units outside `V ∪ V'` is an element of `F` that exchanges `V` and `V'` and fixes the other points.

Let `b_U : Z → U` and `b_W : Z → W` be the maps of the given bisections. Then `W_1 = b_U(W)` and `W_2 = b_U b_U (W)` are clopen subsets of
`U`. They are disjoint: `W_2 ⊆ b_U(U)`, and `U`, `W` are disjoint. Both are images of `W` under compact open bisections. The set
`U_1 = b_W(U) ⊆ W` is such an image of `U`. So the elements `x_1, x_2, y` of part 1 exist.

Conjugation by `b_U` is an isomorphism from `F` onto `F_U`, and by `b_W` one onto `F_W`. So `F_U` and `F_W` are Kazhdan. They are not
abelian: `Z` contains the disjoint nonempty clopen sets `W`, `W_1`, `W_2`, which are images of each other under bisections, so `F` contains
the symmetric group on three letters. So part 1 applies to `F`, and `[F_U,F_U]` is in the kernel `K` of every homomorphism as
described.

If `[F,F]` is simple, then `K ∩ [F,F]` is a normal subgroup of it that contains `[F_U,F_U] ≠ 1` (`F_U` is isomorphic to `F`, which is
not abelian). So `[F,F] ≤ K`. ∎
