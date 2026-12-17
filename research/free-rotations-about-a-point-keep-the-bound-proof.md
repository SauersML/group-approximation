---
rg: 2
id: free-rotations-about-a-point-keep-the-bound-proof
kind: route
title: "Let every direction orthogonal to x decay along a line, integrate the gradient of k_0 along the decay, and glue copies along a tree"
target: free-rotations-about-a-point-keep-the-bound
requires: []
---

Notation as in the claim. Let `V` be the orthogonal complement of `x` in `H_0`.

## 1. The gradient as an operator

Let `r` be the `V`-part of `grad k_0(x)`, and for `S` in `V` and real `c`

    w(cx + S) = (1/2) (V-part of grad k_0(cx + S)  -  c r).

The gradient is homogeneous of degree 1. So `w = 0` for `S = 0`, and `|w(cx + S)| <= C|S|` by the Lipschitz bound. For `m = cx + S` with `S ≠ 0` there is a symmetric operator `L_m` on `V` with

    L_m S = w(m),   |L_m| = |w(m)|/|S| <= C.

In the plane of `S` and `w(m)`, in an orthonormal basis that starts with `S/|S|`, take the matrix with rows `(p, q)` and `(q, -p)`, where `(p, q)` are the coordinates of `w(m)/|S|`; outside the plane take 0. If `w(m)` is a multiple of `S`, take that multiple on the line of `S` and 0 on its complement. Put `L_m = 0` for `S = 0`. This choice depends measurably on `m`, and `L_(sm) = L_m` for real `s ≠ 0`.

## 2. One new group of rotations

Let `K = Rx + L^2(R; V)`, and let `t_a` shift the functions by `a` and fix `x`. For `F` in `L^2(R; V)` let

    S_u = integral over s > u of exp(-(s-u)/2) F(s) ds.

Then `S' = S/2 - F`, and `S_u` tends to 0 for `u` to plus and minus infinity. Put

    k_K(cx + F) = c^2 k_0(x) + integral over R of <L_(cx + S_u) F(u), F(u)> du.

This is invariant under all `t_a` and homogeneous of degree 2.

`H_0` sits in `K` by `cx + v -> cx + v e_0`, with `e_0(u) = exp(-u/2)` for `u > 0` and 0 otherwise. As `|e_0| = 1`, this is isometric. The scalar product of `e_0` and its shift by `a >= 0` is `exp(-a/2)`, which gives point 3. The projection of `z = cx + F` to `H_0` is `y = cx + S_0`. For the rest `n = z - y` we have `|n|^2 = |F|^2 - |S_0|^2`.

**The loss of energy pays for the change of `k`.** For `u > 0` let `F~ = S - F`. Since `(|S|^2)' = |S|^2 - 2<S, F>`,

    |F~|^2 = |F|^2 + (|S|^2)',

so the integral of `|F~|^2` over `u > 0` is that of `|F|^2` over `u > 0`, minus `|S_0|^2`. And with `L = L_(cx + S_u)`

    <LF, F> - <LF~, F~> = <LS, 2F - S> = -2 <w(cx + S_u), S'> = -(d/du) k_0(cx + S_u) + c (d/du) <r, S_u>.

Integrate over `u > 0`. With `q(y) = c<r, S_0>` this gives

    k_K(z) = k_0(y) - q(y) + D(z),
    D(z) = (integral over u > 0 of <LF~, F~>) + (integral over u < 0 of <LF, F>).

By `|L| <= C` and the energy of `F~`, **`|D(z)| <= C|n|^2`**. In particular `D = 0` on `H_0`. The form `q` is quadratic, and `|q(y)| <= C|y|^2`, because `|r| <= 2C`.

## 3. Gluing along a tree

Let `G = G_0 * R` act on its Bass-Serre tree. Its vertices are the cosets `gG_0` and `gR`, and each `g` in `G` is an edge between `gG_0` and `gR`. Give the vertex `gG_0` a copy `gH_0` of `H_0`, the vertex `gR` a copy `gK` of `K`, and let the edge `g` stand for the inclusion of `gH_0` in `gK`. Let `H_1` be the orthogonal amalgam along the tree: starting from `H_0`, each new `gK` is attached over the `gH_0` through which it is reached, and the complements of `gH_0` in `gK` are orthogonal to each other and to `H_0`. The result does not depend on the starting vertex, so `G` acts on `H_1` by orthogonal operators. Put

    k_1(z) = k_0(P_(H_0) z) + sum over all gK of D(g^(-1) P_(gK) z),

where `P` denotes the projections and `g` is the edge at `gK` that points towards the vertex of `H_0`. The complements are orthogonal, so the sum converges and `|k_1(z)| <= C|z|^2`. On `H_0` all terms of the sum are 0. This is point 1.

*An element `h` of `G_0`* fixes the starting vertex and permutes the terms of the sum. So `k_1(hz) - k_1(z) = k_0(hy) - k_0(y)` with `y = P_(H_0) z`, a quadratic form.

*An element `t` of `R`* moves the starting vertex to another neighbour of the vertex of `K`. Every other `gK` lies on the same side of both, so its edge towards the start stays the same. Only the first term and the term of `K` change. Their sum is `k_K(P_K z) + q(P_(H_0) z)` by Section 2, and `k_K` is invariant under `t`. So

    k_1(tz) - k_1(z) = q(P_(H_0) tz) - q(P_(H_0) z),

again a bounded quadratic form. Since `G_0` and `R` generate `G`, point 2 follows. QED

## 4. The two limits

For `t ≠ 1` in `R` and `h ≠ 1` in `G_0`, the complements that belong to the vertices `thR` are orthogonal to each other for different `t`. So `H_1` contains an uncountable orthogonal family if `G_0` is not trivial and `V` is not 0, and on these complements `t_a` is not continuous in `a`. For a countable subgroup of `R` the tree has countably many vertices, if `G_0` is countable.
