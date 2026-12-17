---
rg: 2
id: fading-twist-makes-central-z-extensions-mf-proof
kind: route
title: "Let the twist of the regular representation fall like a logarithm, from a fixed value at the identity to 0, and put the ball into a finite group"
target: fading-twist-makes-central-z-extensions-mf
requires: []
---

Notation as in the claim. `e(x) = exp(2 pi i x)`. MF is used in this form: for every finite `F` in `E` and every `eps > 0` there are `n` and unitaries `u_y` in `U(n)` with `||u_y u_y' - u_{yy'}|| < eps` for `y, y'` in `F`, and `||u_y - 1|| >= c(y)` for `y` in `F`, `y` not 1, where `c(y) > 0` depends on `y` only.

`b(1,h) = b(g,1) = 0`, and associativity gives

    (1)   b(g1,g2) + b(g1 g2, h) = b(g2,h) + b(g1, g2 h).

The length function satisfies `l(g) = l(g^-1)`, `l(gh) <= l(g) + l(h)`, `l(g) = 0` only for `g = 1`, and its balls are finite.

**1. Choices.** Fix once and for all an irrational `theta` in `(0,1)`. Let `F` be a finite set in `E`, with elements `z^a s(g)`. Let `L >= 1` bound `l(g)`, `A` bound `|a|`, and `C` bound `C_g`, over `F`. For `R > 1` put

    t(h) = theta max( 0, 1 - log(1 + l(h)) / log(1 + R) ),     h in G.

So `t(1) = theta`, and `t(h) = 0` as soon as `l(h) >= R`.

**2. The twist changes slowly, compared with the cocycle.** Let `l(g) <= L`, `h` in `G`, and let `r` be the smaller one of `l(h)` and `l(gh)`. The other one is at most `r + L`. As `x -> max(0,x)` doesn't increase distances,

    |t(gh) - t(h)| <= (theta / log(1+R)) log( (1 + r + L)/(1 + r) ) <= (theta / log(1+R)) L/(1 + r).

Also `1 + l(gh) <= 1 + r + L <= (1 + L)(1 + r)`. So for `g1, g2` of length at most `L` that come from `F`, and `|a1| <= A`,

    (2)   |t(g2 h) - t(h)| |b(g1, g2 h) + a1| <= theta L (C (1 + L) + A) / log(1 + R).

**3. The phases on the whole group.** For `y = z^a s(g)` and `h` in `G` put `p(y,h) = t(h)(b(g,h) + a)`. Let `y1 = z^{a1} s(g1)`, `y2 = z^{a2} s(g2)`, so `y1 y2 = z^{a1 + a2 + b(g1,g2)} s(g1 g2)`. Then for every `h`

    p(y2,h) + p(y1, g2 h) - p(y1 y2, h)
      = t(h)( b(g2,h) - b(g1 g2,h) - b(g1,g2) - a1 ) + t(g2 h)( b(g1,g2 h) + a1 )
      = ( t(g2 h) - t(h) )( b(g1, g2 h) + a1 ),

by (1). For `y1, y2` in `F` this is at most the right side of (2) in absolute value.

**4. The finite model.** Let `K` be the ball of radius `R + 2L` in `G`. As `G` is LEF, there are a finite group `Q` and an injective map `f: K -> Q` with `f(gh) = f(g) f(h)` whenever `g, h, gh` are in `K`. Then `f(1) = 1` and `f(g^-1) = f(g)^-1`.

On `l^2(Q)` define, for `y = z^a s(g)` with `l(g) <= 2L`,

    u_y d_x = e(p(y,h)) d_{f(g)x}   if x = f(h) with l(h) <= R,        u_y d_x = d_{f(g)x}   otherwise.

As `f` is injective, `h` is determined by `x`. If `x = f(h)` with `h` in `K` and `l(h) > R`, then `x` belongs to the second case; there `t(h) = 0` and `p(y,h) = 0`. So

    (3)   u_y d_x = e(p(y,h)) d_{f(g)x}   for every x = f(h) with h in K.

**5. Nearly multiplicative.** Let `y1, y2` be in `F`. Then `g1, g2, g1 g2` have length at most `2L` and lie in `K`, so `f(g1) f(g2) = f(g1 g2)`, and both `u_{y1} u_{y2}` and `u_{y1 y2}` send `d_x` to a multiple of `d_{f(g1 g2)x}`. Compare the phases.

- *x = f(h) with l(h) <= R + L.* Then `h` and `g2 h` are in `K` and `f(g2) x = f(g2 h)`. By (3) the phases are `p(y2,h) + p(y1, g2 h)` and `p(y1 y2, h)`. Their difference is bounded in step 3.
- *All other x.* Then `x` isn't `f(h)` with `l(h) <= R`. Neither is `f(g2)x`: if `f(g2) x = f(k)` with `l(k) <= R`, then `h = g2^-1 k` has length at most `R + L`, and `f(g2) f(h) = f(k)`, so `x = f(h)`, against the assumption. So all three phases are 0.

Hence `||u_{y1} u_{y2} - u_{y1 y2}|| <= 2 pi theta L (C(1 + L) + A)/log(1 + R)`, and this is below `eps` for large `R`.

**6. Nothing is lost.** Let `y = z^a s(g)` in `F` be not 1.
- If `g` is not 1, then `f(g)` is not 1, so `u_y` sends `d_1` to a multiple of another basis vector, and `||u_y - 1|| >= sqrt 2`.
- If `g = 1`, then `a` is not 0. We have `t(1) = theta` and `b(1,1) = 0`, so `u_y d_1 = e(theta a) d_1`, and `||u_y - 1|| >= |e(theta a) - 1|`. This is positive because `theta` is irrational, and it depends on `y` only. QED

**Remarks.**
1. If `b(g,h)` is bounded in `h` for each `g`, the logarithm can be replaced by a linear fall `theta max(0, 1 - l(h)/R)`, with an error of order `1/R`.
2. The entries of `u_z` are `e(t(h))` on the ball and 1 elsewhere. The spectrum of `z` in the limit is the arc from 1 to `e(theta)`.
3. A little more than linear growth is allowed. Let `phi` be a positive nondecreasing function with `phi(r + L) <= c_L phi(r)` whose reciprocal has a divergent integral, for example `(1 + r) log(2 + r)`, and suppose `|b(g,h)| <= C_g phi(l(h))`. Let `P(r)` be the integral of `1/phi` from 0 to `r`, and `t(h) = theta max(0, 1 - P(l(h))/P(R))`. In step 2 the change of `t` is at most `theta L/(phi(r) P(R))` and the cocycle at most `C c_L phi(r)`, so the error is of order `1/P(R)`. The other steps stay as they are. (Two readers found this independently.)
4. For residually finite `G` take for `f` the quotient map to `G/N`, where the normal subgroup `N` of finite index meets the ball of radius `2R + 4L` only in 1.
