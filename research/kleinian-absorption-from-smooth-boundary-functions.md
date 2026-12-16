---
rg: 2
id: kleinian-absorption-from-smooth-boundary-functions
kind: route
title: Lipschitz functions on the closed ball give exponentially decaying cocycles, dense because the critical exponent is below 2; for lattices strong 1-boundedness forbids absorption
target: kleinian-factor-absorbs-iff-limit-set-not-sphere
requires:
  - decaying-l2-cocycles-give-free-absorption
---

Use the ball model of `H^n`, with closed ball `B` and Euclidean distance `|.|`. Let `o`
be the centre, moved into the convex hull of `Lambda` by a conjugation. For `x` in `G` let
`r(x)` be the hyperbolic distance from `o` to `x o`, so `r(x^{-1}) = r(x)`, and let `|x|` be
the word length. `C` denotes constants that depend only on `G` and `o`.
`x -> x o` is injective because `G` is torsion-free. Facts used:

- (F1) `G` is cocompact on the convex hull, so `|x| <= C r(x) + C`, and every point of a
  geodesic from `o` to `x o` is within `C` of the orbit.
- (F2) `sum_x e^{-s r(x)} < infinity` for `s > delta(G)`.
- (F3) Points of `H^n` at hyperbolic distance `<= C'` from each other and at distance
  `>= r` from `o` have Euclidean distance `<= C'' e^{-r}`. Conversely, two points at
  distance between `r - C'` and `r + C'` from `o` with Euclidean distance `<= C' e^{-r}` have
  hyperbolic distance `<= C''`. If `p` lies on a ray from `o` beyond the point `z` at distance
  `r` from `o`, then `|p - z| <= 2 e^{-r}`.
- (F4) For `n = 3` and `Lambda` not the sphere, `delta(G) < 2`. (Sullivan 1979, Theorem 7: for convex
  cocompact `G`, `delta` is the Hausdorff dimension of `Lambda` and the
  `delta`-dimensional Hausdorff measure of `Lambda` is positive and finite. If
  `delta = 2`, `Lambda` has positive area, and by Ahlfors it is the sphere.)
- (F5) For `n = 3`, `G` satisfies the strong Atiyah conjecture over `C`, because it is a
  torsion-free 3-manifold group (Kielak-Linton, arXiv:2303.15907, Corollary 1.5).

## 1. Decaying cocycles from Lipschitz functions

For a real Lipschitz function `f` on `B` put

```text
c_f(g)(x) = f(x^{-1} g o) - f(x^{-1} o).
```

It is a cocycle for the left regular representation: with `phi(x) = f(x^{-1} o)`,
`c_f(g) = lambda(g) phi - phi`. The points `x^{-1} g o` and `x^{-1} o` have hyperbolic
distance `r(g)` and are at distance `>= r(x) - r(g)` from `o`. By (F3)
`|c_f(g)(x)| <= C_{g,f} e^{-r(x)}`. By (F1), (F2) and `delta(G) < 2`,
`sum_x |c_f(g)(x)|^2 e^{2 eps |x|} < infinity` for small `eps > 0`. So `c_f` is decaying.

## 2. They are dense

Let `c` be a real `l^2`-cocycle. There is `phi : G -> R` with `c(g) = lambda(g) phi - phi`,
namely `phi(x) = -c(x)(x)`. Put `u(x) = phi(x^{-1})`. Then `c(g)(x) = u(x^{-1} g) - u(x^{-1})`
and

```text
E(u) := sum_s ||c(s)||_2^2 = sum_{s, x} |u(xs) - u(x)|^2.
```

The cocycle of `u` is inner by a vector of `l^2(G)` if `u` is in `l^2(G)`, and it is `c_f` for
`u(x) = f(x o)`. We show: for every `eta > 0` there are a Lipschitz `f` and a finitely
supported `k` with `E(u - f(. o) - k) < eta`.

Let `R > 0` be large and `Y = {y in G : |r(y) - R| <= C}`, a finite set. For `r(x) > R` let
`z(x)` be the point at distance `R` from `o` on the geodesic from `o` to `x o`. By (F1) there
is `y` in `Y` with `y o` within `C` of `z(x)`. By (F3) `|x o - z(x)| <= 2 e^{-R}` and
`|z(x) - y o| <= C e^{-R}`, so `|x o - y o| <= C_1 e^{-R}`. Let

```text
chi_y(p) = max(0, 2 - |p - y o| e^{R} / C_1),
f_R(p) = sum_{y in Y} u(y) chi_y(p) / sum_{y in Y} chi_y(p).
```

On the set of all `x o` with `r(x) > R` the denominator is at least 1. So `f_R` is Lipschitz
there, and we extend it to a Lipschitz function on `B`. If `chi_y(x o) != 0`, then
`|y o - z(x)| <= |y o - x o| + |x o - z(x)| <= C e^{-R}`, so by (F3) `y o` is within `C` of `z(x)`. So for each `x` only
boundedly many `y` occur, and they are at bounded word distance from each other. Let
`v_R = u` where `r(x) <= R` and `v_R(x) = f_R(x o)` where `r(x) > R`. Then
`v_R - f_R(. o)` has finite support, and it remains to see that `E(u - v_R) -> 0`.

Let `osc(y) = max |u(y') - u(y)|` over `y'` at word distance `<= C_2` from `y`, where `C_2` is
chosen larger than all constants that occur in the three cases below. A path of
`C_2` edges lowers `r` by at most a constant. So, with a constant `C_3`,

```text
(1)   sum_{y : r(y) >= R - C} osc(y)^2  <=  C sum_{s} sum_{x : r(x) >= R - C_3} |u(xs) - u(x)|^2  -> 0   (R -> infinity).
```

*Edges with `r(x), r(xs) <= R`* contribute 0.

*Edges with `r(x) <= R < r(xs)` or conversely.* `v_R(xs)` is a weighted mean of values `u(y)`
with `y` at bounded distance from `x`. So the contribution is at most `C` times (1).

*Edges with `r(x), r(xs) > R`.* The contribution of `u` is bounded by (1). For `v_R`, fix `y_0`
in `Y` with `y_0 o` within `C` of `z(x)`. Since `|x o - x s o| <= C e^{-r(x)} <= C e^{-R}`, also
`|z(x) - z(xs)| <= C e^{-R}`, so `z(x)` and `z(xs)` are at bounded distance by (F3), and all `y`
that occur for `x` or `xs` are within word distance `C_2` of `y_0`. The functions `psi_y = chi_y / sum chi` have
sum 1 and Lipschitz constant `<= C e^R` at the points in question, and
`|x o - x s o| <= C e^{-r(x)}`. So

```text
|v_R(x) - v_R(xs)| = |sum_y (u(y) - u(y_0)) (psi_y(x o) - psi_y(x s o))| <= C e^{R - r(x)} osc(y_0).
```

If `y_0` belongs to `x`, then `r(y_0^{-1} x) <= r(x) - R + C`, as `y_0 o` is close to the
geodesic from `o` to `x o`. So for fixed `y_0` the sum of `e^{2R - 2r(x)}` over these `x` is at
most `C sum_g e^{-2 r(g)}`, which is finite by (F2) since `delta(G) < 2`. Summing over `y_0`
and using (1), the contribution tends to 0. This proves density.

## 3. The first L2-Betti number is positive

`G` is not amenable, so the space of inner cocycles is closed in `Z^1`. If
`beta_1^(2)(G) = 0`, every `l^2`-cocycle is inner. Take a Lipschitz `f` with different
values at two points of `Lambda`. If `c_f` is inner, `f(x o)` differs from a constant by a
function in `l^2(G)`. So `f(x o)` tends to one constant as `x -> infinity`, but orbit points
accumulate at every point of `Lambda`. Contradiction.

## 4. Absorption

By 1, 2, 3 and (F4), (F5) (or the assumptions in the paragraph "Any dimension" of the target) all
hypotheses of `decaying-l2-cocycles-give-free-absorption` hold.

## 5. Lattices

Let `Lambda` be the sphere. Then the convex hull is `H^3` and `G` is a cocompact
lattice. So `G` is finitely presented, residually finite (Malcev), hence sofic, and
`beta_1^(2)(G) = 0` (Dodziuk: the L2 Hodge-de Rham theorem, and there are no
`l^2`-harmonic 1-forms on `H^3`). By Shlyakhtenko,
*Von Neumann algebras of sofic groups with beta_1^(2) = 0 are strongly 1-bounded*
(J. Operator Theory 85 (2021), arXiv:1604.08606, Theorem 3.2), `L(G)` is strongly 1-bounded. By
Jung (GAFA 17 (2007), Corollary 3.5 of the arXiv version) every finite generating tuple of a strongly 1-bounded
algebra has `delta_0 <= 1`. But `H = G * Z` is residually finite, and by Shlyakhtenko,
*Lower estimates for microstates free entropy dimension* (arXiv:0710.4111, Theorem 3),
`delta_0(H)` is at least the dimension over `L(H)` of the closure of the space of cocycles
`H -> CH`. For `xi, eta` in `CH` there is such a cocycle, equal to `(g-1) xi` on `G` and to
`(g-1) eta` on `Z`. As `G` and `Z` are infinite these give dimension 2. So `L(H)` is not
strongly 1-bounded, and `L(G)` and `L(H)` are not isomorphic.
