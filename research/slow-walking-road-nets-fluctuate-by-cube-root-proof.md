---
rg: 2
id: slow-walking-road-nets-fluctuate-by-cube-root-proof
kind: route
title: "A road network with slow walking is a bounded local density on Poisson points, so the theorem applies; a dyadic chain of short trips then confines the optimal routes"
target: slow-walking-road-nets-fluctuate-by-cube-root
requires: []
---

## Item 1. The theorem applies

**The theorem used.** [`Comparator/Poisson/Challenge.lean`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/main/lean/Comparator/Poisson/Challenge.lean), `lintegral_exp_rpow_passageTime_le_of_isPoissonProcess`, read on 16 December 2026. We rely on the repository for its proof and did not rebuild it. Let `eta` be a Poisson process in the plane of any intensity `> 0`, and `rho(nu, z)` a function of a measure `nu` and a point `z` which

* (a) is jointly measurable;
* (b) at `z` depends only on `nu` in the closed unit disc around `z`;
* (c) lies between two fixed positive constants;
* (d) moves along when `nu` is moved by a translation or a rotation.

Let `T(u,v)` be the infimum of the integral of `rho` along rectifiable curves from `u` to `v`. Then `mu = lim E T(0, s e_1)/s` exists and `E exp((|T(0, s e_1) - mu s|/(C s^(1/3)))^(3/2)) <= 2` for all `s >= 1`.

**Our density.** Scale the plane so that `l = 1`; the intensity becomes `l^2`. Let `nu_z` be the restriction of `nu` to the closed unit disc around `z`. Put `rho(nu, z) = 1` if `nu_z` is a finite sum of different unit point masses and, by the road rule applied to these points, `z` lies on a road between two of them. Otherwise put `rho(nu, z) = M`.

* *This is the right cost.* If `z` lies on a segment `xy` with `|x-y| <= 1`, all points that decide about `xy` must be seen from `z`. In the general definition this is the assumption that the rule looks only at points within distance `l` of every point of `xy`. For a template inside the lune it holds because, for `p` in the lune, `|p-z| <= max(|p-x|, |p-y|) < |x-y|`. For the Delaunay rule the empty disc has diameter `<= 1` and contains `z`.
* *(a)* Finite sums of different unit masses form a measurable set of measures. Their points can be listed measurably, the rule is measurable, and `z in xy` is a closed condition.
* *(b), (c), (d)* hold by construction, with the bounds `1` and `M`.

A Poisson process is almost surely locally finite without double points, so `T` is almost surely the cost in the claim. The theorem uses the value of `rho` at every point, not almost everywhere, so roads do count although they have area zero. Scaling back changes only the constants, and small `r` are covered by `T_r <= M r`. Finally `|u-v| <= T(u,v) <= M|u-v|` gives `1 <= mu <= M`. QED

## Item 2. Confinement

Divide all costs by `mu`. Now `mu = 1`, `m|u-v| <= T(u,v) <= M|u-v|` with new constants `0 < m <= M`, and the law of `T` is invariant under translations and rotations. Write `‖X‖` for the least `a > 0` with `E exp((|X|/a)^(3/2)) <= 2`. This is a norm, since `exp(x^(3/2)) - 1` is convex and increasing for `x >= 0`. The union bound gives `‖max_{i<=k} |X_i|‖ <= C (log 2k)^(2/3) max_i ‖X_i‖`. By item 1

    ‖T(u,v) - |u-v|‖ <= C |u-v|^(1/3)   if |u-v| >= 1.                              (1)

`C, c` do not depend on `r`, `H` or on the scales below.

**Lemma (all points of a cell at once).** Let `|e| = 1` and `t >= 16`. Let `R` be a rectangle with centre `te` and sides parallel and orthogonal to `e`, of diameter `<= t/8`, whose points have distance `<= t^(2/3)` from the line of `e`. Then `sup_{z in R} (T(0,z) - e.z) <= C t^(1/3) + U` with `‖U‖ <= C t^(1/3)`.

*Proof.* Halve both sides of `R` again and again. For a rectangle of generation `j` with centre `p` put `p' = p - 2^(-j) t e`. In generation 0 this is the point `0`. If `q` is the centre of a child of `p`, then `q' - p' = 2^(-j-1) (te + 2^(j+1)(q-p))`, and `te + 2^(j+1)(q-p)` is a corner of `R`. So the step `q' - p'` has length between `2^(-j-1) (7/8) t` and `2^(-j-1) (9/8) t`. It is longer than its projection to `e` by at most `C 2^(-j) (t^(2/3))^2/t = C 2^(-j) t^(1/3)`. There are `4^(j+1)` such steps. By (1) the largest error `|T(p',q') - |p'-q'||` among them has norm at most `C (j+1)^(2/3) 2^(-j/3) t^(1/3)`. Stop at the first `j` with `2^(-j) t < 4`; until then the steps have length `>= 1`, and the last centre `p'` has distance at most 5 from every point `z` of its rectangle. Add the costs from `0` to `z`. The projections add up to `e.z` up to a constant, and the errors have a finite sum. QED

**The event.** Let `y = r e_1` with `r >= r_0`, `h = H r^(2/3)`, and let a trip from `0` to `y` of cost `<= T(0,y) + 1` pass through `z` at distance `u >= h` from the segment `0y`. Put `D(z) = |z| + |z-y| - r`. Since `T(0,z) + T(z,y) <= T(0,y) + 1`,

    (|z| - T(0,z)) + (|z-y| - T(z,y)) + (T(0,y) - r) >= D(z) - 1.                  (2)

A rotation by 180 degrees exchanges `0` and `y`, so let `|z| <= |z-y|`. Then `z = (a,b)` with `a <= r/2`. Also `m|z| <= M r + 1`, so `|z| <= C r`.

*Lower bound for `D`.* If `a >= 0`, then `u = |b|`, `|z-y| >= r - a` and `|z| - a = b^2/(|z|+a) >= u^2/(2|z|)`. If `a < 0`, then `u = |z|` and `|z-y| >= r`. In both cases `D(z) >= u^2/(2|z|)`.

*Shells.* Let `S(i,k)` be the set of such `z` with `2^i <= |z| < 2^(i+1)` and `2^k h <= u < 2^(k+1) h`, `k >= 0`. Put `s = 2^i`; then `h/2 <= s <= C r`. On `S(i,k)`

    D(z) >= X := (1/4) 4^k H^2 r^(1/3) (r/s) >= c 4^k H^2 r^(1/3).                  (3)

*First term of (2).* Cut the part of the plane that contains `S(i,k)` into cells in polar coordinates around `0`, with radial width `s/100` and angular width `s^(-1/3)/8`. Seen from `0`, `S(i,k)` lies within an angle `C 2^k h/s` of `e_1`, or `2^k h` is of order `s`. So `N <= C(1 + 2^k h/s^(2/3))` cells suffice. Each lies in a rectangle `R` with centre `z_0`, directed along `e = z_0/|z_0|`, with sides `s/50` and `s^(2/3)`. (Here `s >= h/2 >= r_0^(2/3)/2` is large.) Put `z_+ = z_0 + (s/2) e`. Apply the Lemma with origin `z_+`, direction `-e` and `t = s/2`, where the width `s^(2/3)/2` on each side of the axis is at most `t^(2/3)`. For all `z in R`

    T(0,z) >= T(0,z_+) - T(z_+,z) >= T(0,z_+) - e.(z_+ - z) - C s^(1/3) - U.

Since `e.z_+ = |z_+|` and `|z| - e.z <= C s^(4/3)/s`, we get `sup_{z in R} (|z| - T(0,z)) <= C s^(1/3) + V` with `‖V‖ <= C r^(1/3)`.

*Second term.* Do the same with polar coordinates around `y`. For `z in S(i,k)` the distance `|z-y|` is at least `max(r/2, |z|)` and at most `C r`. Use cells of radial width `s/100` and of width `s^(2/3)/8` across. The set `S(i,k)` has diameter `<= 4s`, and across the direction to `y` it has width `<= C 2^k h`; so again `N <= C(1 + 2^k h/s^(2/3))` cells suffice. With `e'` the direction from `y` to the centre `z_0` and `z_- = z_0 + (s/2) e'`, the same computation gives `sup (|z-y| - T(z,y)) <= C s^(1/3) + V'` with `‖V'‖ <= C r^(1/3)`.

*Third term.* `‖T(0,y) - r‖ <= C r^(1/3)` by (1).

**Sum.** Let `H >= H_0` with `H_0` large. By (3) the terms `1` and `C s^(1/3)` are small against `X`. If (2) holds for some `z in S(i,k)`, one of the three terms is at least `X/4`. For the third term this has probability at most `2 exp(-c H^3)`, once for all shells. For the first two the probability is at most

    sum over i, k of C (1 + 2^k H (r/s)^(2/3)) exp(-c (4^k H^2 r/s)^(3/2)),   s = 2^i <= C r.

The numbers `r/s` run through a geometric sequence bounded below, so the sum is at most `C exp(-c H^3)`. For `H < H_0` and for `r < r_0` enlarge `C`: if `r < r_0`, all these trips stay within a fixed distance, so there is nothing to show for large `H`. QED
