---
rg: 2
id: cusped-kleinian-decaying-cocycles-proof
kind: route
title: Collapse a small ball around every cusp, largest cusps last in the composition; the expansion is only a small power because deep cusps are rare along a geodesic
target: decaying-cocycles-dense-for-cusped-kleinian-groups
requires: []
---

## 0. Notation and facts

Ball model of `H^3`; `B` is the closed ball, `|.|` the Euclidean distance, `h(p) = 1 - |p|` the
height. The centre `o` lies in the convex hull `hull(L)` of the limit set. For `x` in `A` let
`r(x) = d(o, x o)`, so `e^{-r(x)} <= h(x o) <= 2 e^{-r(x)}`. `x -> x o` is injective. `S` is a finite symmetric
generating set, `|x|` the word length. `C` denotes constants that depend only on `A, o, S`.

Let `Xi` be the set of parabolic fixed points, `xi_i` the fixed point of `P_i`. As `A` is
geometrically finite there is an `A`-invariant family of disjoint open horoballs `H_xi`, `xi` in `Xi`,
whose closures miss the orbit `A o`, such that `A` is cocompact on `hull(L)` minus their union. The same
is true for the smaller horoballs `H_xi^t` (points of `H_xi` at depth `>= t`). `H_xi` is a Euclidean
ball tangent to the sphere at `xi`; `r_xi` is its radius, and `r_xi < 1/2` as `o` is not in it.

- (G1) The critical exponent `delta` of `A` is `< 2`, so `sum_x e^{-s r(x)} < infinity` for some
  `s < 2` (Sullivan, Acta Math. 153 (1984); Tukia, Acta Math. 152 (1984)).
- (G2) `|xi - xi'| >= 2 (r_xi r_xi')^{1/2}` for `xi != xi'`. The centres of the two balls are
  `(1-r) xi`, `(1-r') xi'`. Disjointness says
  `(r-r')^2 + (1-r)(1-r') |xi-xi'|^2 >= (r+r')^2`.
- (G3) `d(p, H_xi)` is the positive part of
  `log( |p-xi|^2 (1-|p|^2)^{-1} (1-r_xi) r_xi^{-1} )`, and depth is the negative part. So `p` in `H_xi`
  implies `|p-xi|^2 <= 4 r_xi h(p)` and `h(p) <= 2 r_xi`. `H_xi^t` has radius `<= 2 e^{-t} r_xi`.
- (G4) `d(p,q) <= s` implies `|p-q| <= C_s h(p)`. If `|p-q| <= C' h(p)` and `h(q) >= h(p)/C'`,
  then `d(p,q) <= C''`.
- (G5) Only finitely many `r_xi` are larger than a given positive number (disjoint balls).

Functions and cocycles: for `u : A -> R` put `c_u(g)(x) = u(x^{-1} g) - u(x^{-1})`, a cocycle for the left
regular representation, with energy

```text
E(u) = sum_{s in S} ||c_u(s)||_2^2 = sum_{s, x} |u(xs) - u(x)|^2.
```

Every cocycle is of this form. `c_u` is inner by a finitely supported vector if `u` has finite
support. For a function `f` on `B` or on `H^3` write `c_f` for `u(x) = f(x o)`.

## 1. Collapsing all cusps

Let `0 < kappa <= 1/4` and `theta = 4 kappa^2 <= 1/4`. For `xi` in `Xi` let `Phi_xi : B -> B` move
`p` on the segment from `xi` to `p` to the point at distance `kappa r_xi g(|p-xi| / kappa r_xi)` from `xi`, where
`g(t) = 0` for `t <= 1`, `g(t) = 2(t-1)` for `1 <= t <= 2`, `g(t) = t` for `t >= 2`. Then `Phi_xi`

- is constant `= xi` on `|p-xi| <= kappa r_xi`, and the identity on `|p-xi| >= 2 kappa r_xi`;
- moves every point by at most `kappa r_xi`, towards `xi`;
- has Lipschitz constant 2 (radially `g' <= 2`, tangentially `g(t)/t <= 1`).

Enumerate `Xi = {xi_(1), xi_(2), ...}` with radii `r_1 >= r_2 >= ... -> 0`. For `p` in `H^3` we have
`Phi_(j)(p) = p` as soon as `2 kappa r_j <= h(p)`. So

```text
Phi(p) = Phi_(1) Phi_(2) ... Phi_(n) (p)       (n large)
```

is well defined; small cusps are treated first. Say that `p` is *hit* by `j` if, when
`Phi_(j)` is applied, the current point is at distance `< 2 kappa r_j` from `xi_(j)`.

*(a) Radii of hits grow geometrically.* Let `j`, then `i < j` be consecutive hits. After the hit
`j` the point is still within `2 kappa r_j` of `xi_(j)`, and it does not move until the hit `i`. So
`|xi_(j) - xi_(i)| <= 2 kappa (r_j + r_i) <= 4 kappa r_i`, and (G2) gives `r_j <= theta r_i`.

*(b) Few hits.* The first hit has `r_j > h(p)/2 kappa >= e^{-r(p)}`, where `r(p) = d(o,p)`, and all radii are
`< 1/2`. So the number `m(p)` of hits is at most `1 + r(p) / log(1/theta)`.

*(c) Small displacement.* If the last hit so far has radius `r_j`, the total displacement so far
is at most `kappa r_j (1 + theta + theta^2 + ...) <= (4/3) kappa r_j`.

*(d) Constancy.* If `|p - xi_(i)| <= kappa r_i / 2`, then `Phi(p)` depends only on `i`. It is enough that
`p' = Phi_(i+1) ... Phi_(n)(p)` satisfies `|p' - xi_(i)| <= kappa r_i`, because then `Phi_(i)(p') = xi_(i)`. If there
is no hit, `p' = p`. Otherwise let `j > i` be the last hit. Then

```text
|xi_(j) - xi_(i)| <= |xi_(j) - p'| + |p' - p| + |p - xi_(i)| <= (2 + 4/3 + 1/2) kappa r_i <= 4 kappa r_i,
```

so `r_j <= theta r_i <= r_i/4` by (G2), and `|p' - xi_(i)| <= kappa r_i/2 + (4/3) kappa r_i/4 <= kappa r_i`.

*(e) Small loss of regularity.* A map `Phi_(j)` that hits neither `p` nor `q` keeps
`|p-q|`; the others at most double it. So `|Phi(p) - Phi(q)| <= 2^{m(p)+m(q)} |p-q|`.

Let `f` be a Lipschitz function on `B` and `f' = f o Phi` on `H^3` (it depends on `kappa`). By (b), (e), (G4)

```text
(1)    |f'(xs o) - f'(x o)| <= C_f e^{-(1-eta) r(x)},      eta = 2 log 2 / log(1/theta),
```

for `s` in `S`, with `C_f` independent of `kappa`. As `kappa -> 0`, `eta -> 0`. From now on `kappa <= kappa_0`,
where `2 (1-eta(kappa_0)) > s` with `s` from (G1). By (c), `f' -> f` pointwise on `H^3` for
`kappa -> 0`. By (1) and dominated convergence

```text
(2)    E( f'(. o) - f(. o) ) -> 0      (kappa -> 0).
```

## 2. The cocycle of `f'` decays

*Claim.* For `t = t(kappa)` large: if `[o, x o]` meets `H_xi^t`, then `x o` and all `xs o`, `s` in `S`, are at distance
`<= kappa r_xi/2` from `xi`. Let `p` be a point of `[o, x o]` in `H_xi^t`, whose radius is
`rho <= 2 e^{-t} r_xi`. Then `|p-xi| <= 2 rho`, `h(p) <= 2 rho`. The segment is radial, so
`|x o - p| <= h(p) <= 2 rho` and `h(x o) <= 2 rho`. By (G4) `|xs o - x o| <= C h(x o) <= C rho`. So all
distances to `xi` are at most `C e^{-t} r_xi`.

So if `f'(xs o) != f'(x o)`, then by 1(d) the segment `[o, x o]` stays in `hull(L)` minus all `H_xi^t`,
where `A` is cocompact, and therefore `|x| <= C_kappa (r(x) + 1)`. With (1)

```text
sum_x |c_{f'}(s)(x)|^2 e^{2 eps |x|} <= C sum_x e^{-2(1-eta) r(x) + 2 eps C_kappa (r(x)+1)} < infinity
```

for small `eps > 0` (substitute `x -> x^{-1}`, `|x^{-1}| = |x|`). So `c_{f'}(s)` decays for `s` in `S`, and by the cocycle
rule `c_{f'}(g)` decays for every `g`.

*The vectors `z_i`.* For `xi` in `Xi` let `f'(xi)` be the constant value of `f'` near `xi`, see 1(d). Put

```text
z_i(x) = f'(x^{-1} o) - f'(x^{-1} xi_i).
```

Then `c_{f'}(p) = (p-1) z_i` for `p` in `P_i`, since `x^{-1} p xi_i = x^{-1} xi_i`. We show that `z_i` decays.
Fix `e != q` in `P_i`; it acts on the Euclidean plane `bd H_{xi_i}` as a translation. Fix `x`, let
`xi = x^{-1} xi_i` and `w_j = x^{-1} q^j o`, `j` in `Z`. Let `v_j` be the nearest point to `w_j` on the plane
`bd H_xi`, with the point nearest to `o` as origin. Then `v_j = v_0 + j tau` with `|tau|` independent of
`x`, and `d(w_j, v_j)` is a constant. The distance from `o` to a point `v` of this plane is
`log(1/r_xi) + 2 log(1+|v|) + O(1)`, so its height is comparable to `r_xi (1+|v|)^{-2}`, and by
(G3) its Euclidean distance from `xi` is at most `C r_xi (1+|v|)^{-1}`. By (G4) the same holds for `w_j`:
`|w_j - xi| <= C r_xi (1+|v_j|)^{-1}`. For one of the two signs, `<v_0, j tau> >= 0` for all `j` of
this sign, hence `|v_j| >= |j| |tau|`. So with `N = N(kappa)` independent of `x`, `f'(w_j) = f'(xi)` for
`|j| >= N` of this sign. Telescoping gives

```text
|z_i(x)| <= sum_{|j| <= N} |f'(w_{j+1}) - f'(w_j)| = sum_{|j| <= N} |c_{f'}(q)(q^{-j} x)|.
```

This is a finite sum of translates of the decaying function `|c_{f'}(q)|`. So `z_i` decays, and `c_{f'}`
is one of the cocycles in the theorem.

## 3. Lipschitz functions are dense

Let `c` be in `Z^1(A; P)` with `z_i` as in the definition. Write `c = c_u`. The function
`x -> u(x^{-1}) - z_i(x)` is invariant under left multiplication by `P_i`. So we can define
`u(x xi_i) = u(x) - z_i(x^{-1})`; this extends `u` to `A` together with `Xi`, and

```text
T(R) = sum_{r(x) >= R} ( sum_s |u(xs) - u(x)|^2 + sum_i |u(x) - u(x xi_i)|^2 )  -> 0     (R -> infinity).
```

*Claim.* For every `eta' > 0` there are a Lipschitz function `f` on `B` and a finitely supported `k` with
`E(u - f(. o) - k) < eta'`.

By (2) and section 2 this proves the theorem.

**Centres.** The constants are chosen in the order `C_S`, `D` (in (ii), depending only on `A, o, S`), `C_1`, `C_2`, `R`. Let `h` be the height
of the points at distance `R` from `o`. From now on `C` may also depend on `D`, but not on `R`. There
are two kinds of centres:

- `y` in `Y = {y in A : |r(y) - R| <= C_1}`, with `chi_y(p) = max(0, 2 - |p - y o| / C_1 h)`;
- `xi` in `Xi_R`, the set of `xi` for which `H_xi^D` contains a point of height `h`, with
  `chi_xi(p) = max(0, 2 - |p - xi| / alpha_xi)`, `alpha_xi = 4 (r_xi h)^{1/2}`.

Both sets are finite. For `xi` in `Xi_R`, (G3) for `H_xi^D` gives `h <= 4 e^{-D} r_xi`. So
`alpha_xi >= h`. A centre is *active* at `p` if its function is positive there.

*(i) Covering.* If `r(x) > R`, some centre has `chi >= 1` at `x o`. Let `z` be the point of `[o, x o]` at
distance `R` from `o`, so `|x o - z| <= h`. If `z` is in `H_xi^D`, then
`|x o - xi| <= 2 (r_xi h)^{1/2} + h <= alpha_xi`. Otherwise `z` is in the part of `hull(L)` where `A` is
cocompact, so `z` is within `C` of some `y o`, and `|x o - y o| <= C_1 h` if `C_1` is large.

*(ii) Two different `xi, xi'` in `Xi_R` are never active at points `p, p'` with `|p-p'| <= C_S h`,* where
`C_S` is the constant of (G4) for the lengths `r(s)`, up to a factor. Let `r_xi' <= r_xi`. Otherwise, by (G2),
`2 (r_xi r_xi')^{1/2} <= 8 (r_xi h)^{1/2} + 8 (r_xi' h)^{1/2} + C_S h <= C (r_xi h)^{1/2}` with `C` independent of
`D`. So `r_xi' <= C h <= 4 C e^{-D} r_xi'`, which is false for large `D`.

*(iii) If `y` is active at `p` and `xi` at `p'` with `|p-p'| <= C_S h`, then `d(y o, H_xi) <= C`.* Indeed
`|y o - xi| <= C (r_xi h)^{1/2}` and `h(y o) >= h/C`; use (G3).

*(iv) If `y, y'` are active at `p, p'` with `|p-p'| <= C_S h`, then `d(y o, y' o) <= C`,* by (G4). So
`y^{-1} y'` is in a finite set that does not depend on `R`.

For `y` in `Y` let `osc(y)` be the maximum of `|u(y') - u(y)|` over the `y'` with `d(y o, y' o) <= C_2` and of
`|u(xi) - u(y)|` over the `xi` with `d(y o, H_xi) <= C_2`, where `C_2` is larger than the constants in
(iii), (iv). In the second case, since `A_xi` is cocompact on `bd H_xi`, there is `x` with `x xi_i = xi` for some
`i` and `d(x o, y o) <= C`. So `osc(y)^2` is at most `C` times a sum of boundedly many terms of `T`, each
term is used for boundedly many `y`, and

```text
(3)    sum_{y in Y} osc(y)^2 <= C T(R - C) -> 0.
```

**The function.** On the set of all `x o` with `r(x) > R` let

```text
f = sum_w u(w) psi_w,      psi_w = chi_w / sum_{w'} chi_{w'},
```

the sums over all centres `w`. The denominator is at least 1 there and there are finitely many
centres, so `f` is Lipschitz, and we extend it to a Lipschitz function on `B`. Let `v(x) = u(x)`
for `r(x) <= R` and `v(x) = f(x o)` for `r(x) > R`. Then `v - f(. o)` has finite support. It remains to show
`E(u - v) -> 0` for `R -> infinity`. Consider an edge `(x, xs)`.

*Both `r(x), r(xs) <= R`.* No contribution.

*Exactly one is larger than `R`,* say `x'` in `{x, xs}`. Then `|r(x') - R| <= C`, so `x'` is in `Y` (`C_1` large) and it is
active at `x' o`. By (iii), (iv) all centres active there are among those in the definition of `osc(x')`. The contribution is
`|u(x') - f(x' o)|^2 <= osc(x')^2`. The sum is at most `C` times (3).

*Both are larger than `R`.* The part `2 |u(xs) - u(x)|^2` sums to at most `2 T(R)`. For `f`: if no `y` in `Y` is
active at `x o` or `xs o`, then by (i) and (ii) one and the same `xi` is the only active centre at
both points, and `f(x o) = f(xs o)`. Otherwise let `y_0` in `Y` be active at one of them. The number of centres active at
`x o` or `xs o` is bounded, by (ii) and (iv), and all of them occur in `osc(y_0)`. The
functions `psi_w` have Lipschitz constant `<= C/h` for this pair of points. Since the `psi_w` add up
to 1,

```text
|f(xs o) - f(x o)| = |sum_w (u(w) - u(y_0)) (psi_w(xs o) - psi_w(x o))| <= C osc(y_0) e^{R - r(x)}.
```

For given `y_0` let `x = y_0 g`. With `z` as in (i), `|z - y_0 o| <= C h`, so `d(z, y_0 o) <= C` and
`r(x) = R + d(z, x o) >= R + r(g) - C`. So the sum of `e^{2R - 2r(x)}` over these `x` is at most
`C sum_g e^{-2 r(g)} < infinity`. Summing over `y_0`, the contribution is at most `C` times (3). This proves
the claim and the theorem.
