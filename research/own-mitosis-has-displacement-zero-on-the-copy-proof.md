---
rg: 2
id: own-mitosis-has-displacement-zero-on-the-copy-proof
kind: route
title: "The displacement of the diagonal copy contains those of the two commuting copies at right angles, so it is at least twice itself"
target: own-mitosis-has-displacement-zero-on-the-copy
requires: []
---

Let `r` be the linear part of the action `a`, and `b_v(g) = a(g)v - v`. Then `b_v(gk) = b_v(g) + r(g) b_v(k)`. Write `f' = s f s^-1` and `L' = s L s^-1`. In all sums `f` runs through `T`.

**1. One number for three families.** The infima over `v` of

    sum |b_v(f)|^2,      sum |b_v(f')|^2,      sum |b_v(f f')|^2

are the same number `E`. For `k` in `B` we have `|b_v(k f k^-1)| = |b_w(f)|` with `w = a(k)^-1 v`; take `k = s` and `k = d`, as `f f' = d f d^-1`.

**2. Two projections.** Let `Q` be the projection to the vectors fixed by `r(L')`, and `Q'` the projection to the vectors fixed by `r(L)`. `L` and `L'` commute, so `Q` commutes with `r(L)`, `Q'` with `r(L')`, and `Q` with `Q'`.

For `g, k` in `L` we have `Q' r(g) = Q'`, so `Q' b_v(gk) = Q' b_v(g) + Q' b_v(k)`. Thus `Q' b_v` is a homomorphism from `L` to a real vector space, and it is 0, since `Hom(L, R) = 0`. In the same way `Q b_v = 0` on `L'`.

Apply `Q` to `b_v(f f') = b_v(f) + r(f) b_v(f')`, and `Q'` to `b_v(f' f) = b_v(f') + r(f') b_v(f)`; note `f f' = f' f`. This gives

    Q b_v(ff') = Q b_v(f),      Q' b_v(ff') = Q' b_v(f'),      Q Q' b_v(ff') = 0.

As `Q` and `Q'` commute, `|b_v(ff')|^2 >= |Q b_v(f)|^2 + |Q' b_v(f')|^2`.

**3. `Q` loses nothing of the infimum.** Claim: `sum |Q b_v(f)|^2 >= E` for all `v`.
Each `b_v(f)` is affine in `v`, so the lists `(b_v(f))_f` form an affine space. Let `D` be its closure and `d_0` the shortest element of `D`; so `|d_0|^2 = E`. For `g` in `L'` we have `r(g) b_v(f) = b_w(f)` with `w = a(g)v`, because `g` commutes with `f`. So `r(g)` maps `D` to itself. As the shortest element is unique, `d_0` is fixed by `r(L')`, that is, `Q d_0 = d_0`. For `z` in `D` we have `<z, d_0> = |d_0|^2`, hence `<Qz, d_0> = |d_0|^2` and `|Qz| >= |d_0|`. This is the claim. In the same way `sum |Q' b_v(f')|^2 >= E`.

**4.** So `sum |b_v(ff')|^2 >= 2E` for all `v`. The infimum of the left side is `E`, a finite number. So `E >= 2E` and `E = 0`.

**5. The convex hull.** Let `K` be the closed convex hull of the orbit of `0` under `B`. It is mapped to itself by `a(B)`. The nearest-point projection to `K` commutes with `a(B)` and doesn't increase distances. So the infimum over `K` is 0, too, and by continuity the infimum over the convex hull itself. QED
