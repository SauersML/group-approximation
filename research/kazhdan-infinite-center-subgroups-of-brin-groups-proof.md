---
rg: 2
id: kazhdan-infinite-center-subgroups-of-brin-groups-proof
kind: route
title: "Integer labels over nV, acting on one more coordinate by powers of an element of V"
target: kazhdan-infinite-center-subgroups-of-brin-groups
requires:
  - labelled-brin-groups-inherit-property-t
  - brin-groups-nv-are-kazhdan-for-large-n
  - brin-groups-nv-are-fp-and-simple
---

Let `n >= 1` be such that `nV` has property (T). By `brin-groups-nv-are-kazhdan-for-large-n` this holds for all `n >= n_0`, for some `n_0 >= 1`, so the first statement follows from the second with
`N = n + 1`. Let `C` be the Cantor set of infinite binary sequences, `X = C^n`, `A = LC(X,Z)` written additively, and `K = A x| nV` with `(g.f)(x) = f(g^{-1}x)`.

**Property (T).** This is `labelled-brin-groups-inherit-property-t`.

**Center.** A constant map is fixed by `nV` and commutes with `A`, so it is central. Conversely let `(f,g)` be central. It commutes with the
indicator function `1_U` of every clopen `U`, so `1_{gU} = 1_U` for all `U`, and `g = 1`. Then `f` is invariant under `nV`. For any two points `x`, `y` of `X` there are
disjoint bricks around them (or `x = y`) on which `f` is constant, and an element of `nV` that maps the first brick onto the second (Step 0 of `labelled-brin-groups-inherit-property-t-proof`). So `f` is constant.
The center is infinite cyclic.

**No finite quotients.** Let `q` be a homomorphism from `K` to a finite group. `nV` is infinite and simple (`brin-groups-nv-are-fp-and-simple`), so `q` is trivial
on `nV`. So `q(1_U) = q(1_{gU})` for all `g` in `nV`. The group `nV` is transitive on nonempty proper clopen sets (the same Step 0), so `q(1_U)` is the same element `e` for all of them. Take
disjoint nonempty clopen `U`, `U'` whose union is not `X`. Then `1_U + 1_{U'}` is the indicator function of the union, so `e^2 = e` and `e = 1`. These functions generate `A`,
because `1_X = 1_U + 1_{X - U}`. So `q` is trivial.

**Embedding in (n+1)V.** Let `h` in `V` have infinite order. For `f` in `A` and `g` in `nV` define a homeomorphism of `X x C` by

    P(f,g)(x,t) = (gx, h^{f(gx)}(t)).

Then `P(f,g) P(f',g')(x,t) = (gg'x, h^{f(gg'x) + f'(g'x)}(t))`, and `f'(g'x) = (g.f')(gg'x)`. So `P` is a homomorphism on `K`. It is injective, since the first coordinate
determines `g` and `h` has infinite order. The map `P(f,g)` is in `(n+1)V`: cut `X` into bricks `B` on which `g` is a prefix replacement and `f(gx)` is a constant `k`, and cut `C` into cylinders
`D` on which `h^k` is a prefix replacement. On each `B x D` the map is a product of prefix replacements.

This construction is the usual one for fibred subgroups. See `kazhdan-subgroups-of-fibred-subgroups-of-nv-are-finite`, Theorem 2 (that page shows that `C(X,L) x| H` has an infinite Kazhdan subgroup exactly when `H` or `L` has one, which agrees with this example, where `H = nV`), and the appendix of
arXiv:2610.09524 by Fournier-Facio, where labels in `Z/2` are used.
