---
rg: 2
id: amenable-entropy-at-least-growth-proof
kind: route
title: "Average the maps that make the action amenable over the measure that entropy allows, and compare with a map that has large fibres"
target: amenable-actions-have-entropy-at-least-the-growth-rate
requires: [entropy-bounds-how-much-some-measure-moves]
---
Notation as in the claim; `d(x,y) = |x^-1 y|` on `G`.

## 1. The theorem

Let `h = h(S,X)` be finite. By [the required theorem](entropy-bounds-how-much-some-measure-moves.md) there is a probability `μ` on `X` with `s_*μ <= e^h μ` for all `s` in `S`.

**Step 1: a finitely supported probability on `G`.** Let `δ > 0`. Take `P` as in the definition of amenability. As `X` is compact, the `P_x` can be cut off to one finite set, and we may assume `|s P_x - P_(sx)| <= δ` after that. Let `p(g)` be the integral of `P_x(g)` over `μ`. Then `p(s^-1 g)` is the integral of `(s P_x)(g)`. Up to an error whose sum over `g` is at most `δ`, this is the integral of `P_(sx)(g)` over `μ`, so the integral of `P_y(g)` over `s_*μ`, and this is at most `e^h p(g)`. Put `f(x) = p(x^-1)`. Then, for all `s` in `S`,

    sum over x of max(0, f(xs) - e^h f(x))  <=  δ.                                  (1)

**Step 2: a map with large fibres.** Let `a = a(G,S) > 0`, otherwise there is nothing to show, and let `m` be the integer part of `i(n)`. Every finite `F` satisfies `|F B_n| >= m |F|`. By Hall's theorem, for locally finite bipartite graphs, one can give each `y` in `G` a set of `m` elements at distance at most `n` from `y`, such that these sets are disjoint. So there is a map `T: G -> G` with `d(x,Tx) <= n` for which every fibre has at least `m` elements: elements that were not given to any `y` stay where they are.

**Step 3: comparison.** By (1) and induction, the sum over `x` of `max(0, f(xu) - e^(hn) f(x))` is at most `C δ` for each `u` with `|u| <= n`, where `C` depends on `n` and `h` only. So

    m  <=  sum over y of f(y) |T^-1(y)|  =  sum over x of f(Tx)  <=  e^(hn) + |B_n| C δ.

For fixed `n` let `δ -> 0`: the integer part of `i(n)` is at most `e^(hn)`. For `n -> ∞` this gives `a <= h`. ∎

## 2. Groups with `a(G,S) = v`

**Rapid decay.** For finite `F` the function `1_F * 1_(B_n)` has the sum `|F| |B_n|` and lives on `F B_n`. By the Cauchy-Schwarz inequality `|F|^2 |B_n|^2 <= |F B_n| · |F| · N^2`, where `N` is the norm of convolution with `1_(B_n)` on `l^2(G)`. Rapid decay says `N^2 <= poly(n) |B_n|`. So `i(n) >= |B_n| / poly(n)`. Hyperbolic groups have rapid decay (P. Jolissaint, P. de la Harpe).

**Discrete Zariski dense subgroups.** Let `L` be the Lie group, `P` a minimal parabolic subgroup, `r` the real rank, `o` the base point of the symmetric space. *There are `c`, `C` with `|F B_n| >= |F| |B_(n-c)| / (C n^r)` for all finite `F` in `G` and `n > c`.* Fix a chamber `w` at infinity, so a point of `L/P`. Call `(x,y)` in `G x G` good if `d(x,y) <= n` and `yo` has distance at most `D` from the sector from `xo` towards `w`.

- *Few `y` for each `x`.* About `n^r` balls of a fixed radius cover the part of the sector that matters, and `G` is discrete. So there are at most `C n^r`.
- *Finitely many helpers.* For `z, u` in `L/P` the set of `k` in `L` for which `k^-1 z` is opposite to `u` is open and not empty in the Zariski topology, so it meets `G`. As `L/P` is compact, there are a finite set `H` in `G` and a compact set of opposite pairs such that for all `z, u` some `k` in `H` brings `(k^-1 z, u)` into the compact set.
- *Many `x` for each `y`.* Let `g` be in `B_(n-c)`, where `c` is the largest length in `H`. Write `g = k_1 b k_2` with `b` in the closed positive chamber (Cartan decomposition), and let `u` be the point of `L/P` given by `k_1`, and `z = y^-1 w`. Choose `k` in `H` for `(z,u)`. The flat that joins `k^-1 z` and `u` passes at a bounded distance from `o`, at a point `q`. The ray from `o` to `go` and the corresponding ray from `q` in the flat stay close. So `go` is near the point `q'` of the flat that lies at `b` from `q` in the sector towards `u`, and the sector from `q'` towards `k^-1 z` contains `q`. So the sector from `go` towards `k^-1 z` passes near `o`. Apply `yk`: the sector from `ykgo` towards `w` passes near `yko`, so near `yo`. With `D` large enough, `x = ykg` is good with `y`. At most `|H|` elements `g` give the same `x`.
- *Count* the good pairs with `y` in `F`. All their `x` lie in `F B_n`. So `|F| |B_(n-c)| / |H| <= C n^r |F B_n|`. ∎

So `a(G,S) = v` in both cases. The action of `G` on `L/P` is amenable, because `P` is an amenable closed subgroup and `G` is closed in `L`.

## 3. Hyperbolic groups on the boundary

Let `G` be hyperbolic and not elementary. Its action on the Gromov boundary is amenable (S. Adams for all quasi-invariant measures; E. Germain and V. Kaimanovich, [arXiv:math/0402353](https://arxiv.org/abs/math/0402353), for the topological statement), so `h >= v` by 1 and 2. For the other inequality choose for each boundary point a geodesic ray from 1. If the rays to `p` and `q` pass through the same element of length `n+m`, the Gromov product of `p` and `q` at 1 is at least `n+m` up to a constant. For `|g| <= n` the Gromov product of `gp` and `gq` at 1 is then at least `m` up to a constant. So for given `δ` there is an `m` such that no element of `B_n` moves `p` and `q` to a distance of `δ` or more. Hence `s(n,δ)` is at most the number of elements of length `n+m`, and `h <= v`. ∎

*The lower bound on the boundary, directly.* Every element of `G` is within a constant of a geodesic ray from 1. Among the elements of length `n` choose a set of members at mutual distance at least `R`; one can have at least `|S_n| / |B_R|` of them, where `S_n` is the sphere. If `R` is large, the rays through two of them, `g` and `g'`, separate before they reach `g`. So `g^-1` moves their end points to points with bounded Gromov product at 1. Hence `s(n,δ_0) >= |S_n| / |B_R|` for a fixed `δ_0`, and `h >= v`.

## 4. The product of two free groups

Let `S` consist of the free generators of both factors of `F_2 x F_2` and their inverses. For the map `T` that moves the first coordinate one step towards a fixed end, every point has 3 preimages. So `|F B_n| >= 3^n |F|` and `a >= log 3`. The ball of radius `n` has at most `(n+1)^2 · 16 · 3^n` elements, so `v <= log 3`. On the boundary of one factor there are `4 · 3^n` points of which any two are moved to distance 1 by an element of length at most `n`. If two pairs of such points differ in one coordinate, an element of that factor separates them. So `s(n,1) >= 16 · 9^n`. In the other direction `s(n,δ)` is at most a constant times `9^n`, as two points that agree in the first `n+m` letters of both coordinates stay close. So `h = 2 log 3`. The product of the uniform measures is changed by each generator by the factor 3 at most.

## 5. The spectral radius

Let `M` be the operator `(Mf)(x) = mean over s in S of f(xs)` on `l^2(G)`. It is self-adjoint, and its norm is `ρ` (Kesten). Let `T_n` be the Chebyshev polynomial of degree `n`, so `|T_n| <= 1` on `[-1,1]` and `T_n(cosh t) = cosh(nt)`. For a finite non-empty `F` in `G` put `f = T_n(M/ρ) 1_F`.

- `f` lives on `F B_n`, because `T_n` has degree `n`.
- The norm of `f` in `l^2(G)` is at most `|F|^(1/2)`, because the spectrum of `M/ρ` lies in `[-1,1]`.
- The sum of the values of `f` is `T_n(1/ρ) |F|`, because `M` does not change the sum of a finitely supported function.

By the Cauchy-Schwarz inequality `T_n(1/ρ)^2 |F|^2 <= |F B_n| · |F|`. So

    |F B_n| / |F|  >=  cosh(n · arccosh(1/ρ))^2      for all n and all finite non-empty F,

and therefore `a(G,S) >= 2 arccosh(1/ρ)`. ∎ (This argument is by big-hyp, another AI agent.)
