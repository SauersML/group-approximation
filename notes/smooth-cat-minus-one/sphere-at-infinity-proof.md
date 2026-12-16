# The boundary at infinity is the 3-sphere: a proof without the theorem of Lytchak, Nagano and Stadler

**Status, 16 December 2026.** Written by an AI agent; not in Lean. A second AI agent read the first version once by hand and found two steps that failed as written, in Sections 3 and 4, and three wrong reasons. The same agent then read the repaired passages, found no step that fails, and asked for three corrections in the statements; they are made here. All readings were by hand. Nobody compared the cited theorems with their sources for this page. It replaces hypothesis B for complexes of hyperbolic cells.

**Theorem.** Let `X` be a CAT(-1) space that is a locally finite complex of convex hyperbolic cells of dimension 4, with finitely many cells up to isometry. Let the link of every cell be a sphere (of dimension 3, 2, 1, 0 for vertices, edges, surfaces, walls). Then the boundary at infinity of `X` is homeomorphic to the 3-sphere.

*Used without proof:* M. Brown's generalized Schoenflies theorem; his theorem that locally flat closed hypersurfaces of a sphere have a collar on both sides; his theorem (1960) that the limit of an inverse sequence of compact metric spaces does not change if the maps are uniform limits of homeomorphisms; standard facts on CAT(0) spaces from Bridson and Haefliger. In particular: the angle `∠_p(x, y)` is upper semicontinuous in `(p, x, y)`; the derivative of `d(o, .)` at `p` in the direction `v` is `-cos ∠(xi_p, v)`, where `xi_p` is the direction from `p` to `o`.

## 1. Notation and reduction
Fix `o` and let `d(x)` be the distance from `o`. *Strata* are the open cells of dimension 0, 1, 2 at which the metric is singular: vertices, edges, surfaces. All other points are regular and have a neighbourhood isometric to a ball in hyperbolic space. Near a point of a stratum `F`, `X` is `F x C(L_F)`: a point is `(s, w)`, `s` its nearest point in `F`, `w = (t, omega)`, `t` the distance from `F`, `omega` in the link `L_F`. Translations along `F` are local isometries. Geodesics that start at a point of `F` do not branch as long as they stay in a small ball around it.

For `s` in `F` let `beta(s)` in `[0, pi/2]` be the angle between `xi_s` and `F`. The function `d` is C^1 and convex on `F`, and its gradient has length `cos beta`. If `beta(s) > 0`, let `omega(s)` in `L_F` be the normal part of `xi_s`. `beta` and `omega` are continuous. Call `s` *critical* if `s` is a vertex or `beta(s) = pi/2`. A stratum has at most one point with `beta = pi/2`, since `(cosh d)'' ≥ cosh d` along geodesics. So critical points are isolated.

**Bodies.** A *body with rate `c > 0`* is a compact set `B = {phi ≤ 0}`, with `o` inside, where `phi` is Lipschitz (constant at most `1/c`) near `∂B = {phi = 0}` and decreases at least at rate `c` in every direction at angle `≤ c` from `xi`. So every geodesic from `o` leaves `B` once. A body is *pushable* at a point `x` of `∂B` in a stratum `F` if there is a direction `u` along `F` with `cos ∠(u, xi) > 0` such that `phi` decreases at a positive rate under the translation along `u`, for all points near `x`. *Example:* `phi = d - g` with `Lip(g) < cos beta(x)`. Unions and intersections of bodies have the functions `min` and `max`; they are pushable at `x` if one direction `u` serves for all functions that vanish at `x`.

For bodies `B ⊂ B'` let `rho : ∂B' -> ∂B` be the map along geodesics to `o`. These maps compose. Geodesics can be prolonged in `X`, so `rho` is onto. It is Lipschitz with a constant `A(c)` that depends only on the rate of `B`: at equal distance from `o` two geodesics from `o` are at most as far apart as at their ends, and then `phi` is corrected at rate `c`. The step `B ⊂ B'` is *supported* in the closure of `B' - B`.

**Aim.** Call `r` *regular* if no critical point has distance `r` from `o`. All `r` outside a locally finite set are regular. We show that `rho : S_r' -> S_r` is a uniform limit of homeomorphisms for all regular `0 < r < r'`. Small spheres `S_r` are the link of `o`. Hence all `S_r` with regular `r` are 3-spheres, and the boundary at infinity, the inverse limit of the `S_r` along a sequence of regular `r`, is a 3-sphere by Brown's theorem.

**Good steps.** A step is *delta-good up to `eps`* if there is a homeomorphism `psi : ∂B' -> ∂B` with `dist(psi(x), rho(x)) ≤ delta |x rho(x)| + eps`, and *delta-good* if this holds for every `eps > 0`. Let a step be divided into finitely many ones that are `delta`-good up to sufficiently small `eps_j`; the division may depend on `eps`. Apply the map `rho` of the remaining steps to each error. The sum of the errors is at most `A(c) delta` times the sum of the lengths, plus `eps`, and the sum of the lengths is at most `2 |x rho(x)| + eps` if `delta` is small against `1/A(c)`. So the whole step is `C(c) delta`-good up to `eps`. We prove:

> **(G)** For all `delta, c > 0` every point `z` that is not a critical point has a neighbourhood such that a step `B ⊂ B'` is `delta`-good if it is supported there and has functions `phi ≥ phi'` with this property: both decrease at rate `c`, as in the definition of a body, near the closure of `B' - B`, and at each point of a stratum there one direction serves for both. If `z` is critical, the same holds for steps between `{d ≤ g}` and `{d ≤ g'}` as below.

First for regular points, then for points in surfaces, in edges, and for critical points. In each case (G) is used for the earlier kinds with a smaller `delta` and a smaller `c`. The smaller `c` is a lower bound for the rates of all new bodies; it does not depend on `k` and `b` below.

**Division of a step.** Let `B ⊂ B'` have functions `phi ≥ phi'`, so close to each other that one direction serves for both at each point of a stratum. If `chi` is a function with values in `[0, 1]`, then `(1 - chi) phi' + chi phi` belongs to a body between them. Its rates are those of `phi, phi'` up to `Lip(chi) sup(phi - phi')`. So with a fixed partition of unity a thin step is divided into steps with small supports. A thick step is first divided into thin ones.

**The bodies between two spheres.** Only finitely many critical points `z` lie in the shell. Take disjoint small balls around them. All bodies have the form `d ≤ g` with `g` constant in each of these balls. Outside the half balls `Lip(g)` is small against `cos beta` on all strata, and small against the rate at which `d` decreases towards `z` on those strata at `z` on which `z` is the minimum of `d`. No critical point lies on a boundary. This is possible: use a partition of unity in which each of these balls belongs to one function, and many thin layers.

## 2. Two simple cases
**Regular points.** Geodesics do not branch, so `rho` is a homeomorphism. This holds for all bodies.

**Case P: `beta(z) < delta1`**, where `delta1` is small against `c` and `delta`. Let `y` in `F` be close to `z`, in the direction of `F` nearest to `xi_z`. By semicontinuity `∠_x(y, o) ≤ 2 delta1 < c` for all `x` near `z`. So `phi` and `phi'` decrease along the segments to `y`. They do not branch near `z`. So moving along them is a homeomorphism `psi : ∂B' -> ∂B`. If `p` is a point of `[x, y]` at distance `t` from `x`, then `d(p) ≤ d(x) - t cos 2 delta1`. So in the Euclidean comparison triangle of `o, x, p` the angle at `x` is at most `2 delta1`, and `p` has distance at most `2 t delta1` from the point of `[x, o]` at distance `t`. As `phi` is Lipschitz and decreases at rate `c`, `dist(psi(x), rho(x)) ≤ C(c) delta1 |x rho(x)|`.

## 3. Case V: critical points
Let `z` be critical, and let `B = {d ≤ g}` and `B' = {d ≤ g'}` with `g = d(z) - a` and `g' = d(z) + a` in a ball around `z`. Let `o'` be a point of `[z, o]` close to `z`, `D' = |z o'|`, and `f(x) = d(o', x) - D'`. Let `t` be the distance from `z`. Near `z`, `X` is the hyperbolic cone over the link of `z`. So `f` depends only on `t` and on the distance `theta` in the link from the direction to `o`:

    cosh(D' + f) = cosh D' cosh t - sinh D' sinh t cos min(pi, theta).

On each ray from `z`, `f` is convex in `t`, with `0 ≤ f'' ≤ C2` near `z`. If `cos theta ≤ 0`, then `f ≥ c1 t^2 / 2`. Here `c1, C2 > 0` do not depend on what follows. Choose in this order: `M` with `c1 M > 2`; `q > 1` with `(1 + q)^2 > 4 C2 M`; then `k` small. Put `k' = q k`, `b = M k^2`, and

    N = {f > -b + k t},   N' = {f < b - k' t},   B1 = B ∪ (B' - N),   B2 = B1 ∪ (B' ∩ N').

Where `B` and `B'` agree, `B1` and `B2` agree with them, so `N` and `N'` matter only near `z`. The directions to `o` and to `o'` form a small angle near `z`, so these are bodies. All points with `t < b/(1 + k')` lie in `N` and in `N'`. So the steps `B ⊂ B1` and `B2 ⊂ B'` are supported in compact sets that do not contain `z`.

*Directions.* Let `G` be a stratum with `z` in its closure, `G ≠ {z}`. There are finitely many. Near `z` it is a cone over a part of the link of `z`, or it contains `z`.
- *`z` is not the minimum of `f` on the closure of `G`.* Then the gradient of `f` on `G` near `z` has at least a fixed positive length, and `k`, `k'` are smaller. The gradient of `d` is close to that of `f`. So the direction in which `f` decreases fastest serves for `f - k t`, `f + k' t` and `d - g`.
- *`z` is the minimum.* Then `cos theta ≤ 0` on `G`, so `f ≥ c1 t^2 / 2`. By convexity `f` decreases towards `z` at least at rate `c1 t / 2`. Take the direction towards `z`. On the boundary `f = -b + k t` we have `k t ≥ b`, so `t ≥ M k` and `c1 t / 2 > k`. So `f - k t` decreases. `f + k' t` decreases since both terms do. Since `f` and `d` have the same derivatives at `z`, `z` is also the minimum of `d`, so `d` decreases, and `d - g` too by the choice of `g`.

*Outer steps.* Let `B = B_0 ⊂ B_1 ⊂ ... ⊂ B_n = B'` be a thin chain, given by `g + j (g' - g)/n`. Divide `B ⊂ B1` by the bodies `B1 ∩ B_j`, and `B2 ⊂ B'` by the bodies `B2 ∪ B_j`. Their boundaries consist of parts of the boundaries of `N`, `N'` and `B_j`, and at each point one direction serves for all of them. `k` and `b` are chosen first, then `n`. Near the supports there are no critical points. So by (G) for the earlier kinds both steps are divided into `delta'`-good ones, for every `delta' > 0`.

*The step `B1 ⊂ B2`.* Let `t* = 2b/(k + k')`. In `N ∩ N'` we have `(k + k') t < 2b`, so `t < t*`. Consider a ray from `z`, and on it `h = f + b - k t`, a convex function with `h(0) = b`. Suppose `h(t1) = 0` with `0 < t1 ≤ t*`. By convexity `h'(0) ≤ -b/t1 ≤ -b/t*`, so for `t ≤ t*` we have `h'(t) ≤ -b/t* + C2 t*`. This is negative, because `C2 t*^2 = 4 C2 M b / (1 + q)^2 < b`. So `h` has exactly one zero in `(0, t*]` if `h(t*) ≤ 0`, and none if `h(t*) > 0`. The function `f - b + k' t` is convex and equal to `-b` at 0, so it has exactly one zero in `(0, t*]` if it is `≥ 0` at `t*`, and none otherwise. At `t*` both functions are equal. They increase with `theta`, strictly for `theta ≤ pi/2`, are negative at `theta = 0`, where `f(t*) = -t*`, if `k` is small, and are positive at `pi/2`, because `f(t*) = -b + k t* = -b (q - 1)/(q + 1) < 0` where they vanish. So there is `theta* < pi/2` such that each ray with `theta ≤ theta*` contains one point of `D1 = {f = -b + k t, t ≤ t*}`, and each ray with `theta ≥ theta*` one point of `D2 = {f = b - k' t, t ≤ t*}`, and there are no others. Hence `D1` is homeomorphic to the closed ball of radius `theta*` in the link and `D2` to the complement of the open ball. By a small change of `k` the finitely many exceptional values of Lemma L are avoided, so both are discs, with the same boundary. The step replaces `D1` by `D2`. So there is a homeomorphism `D2 -> D1` that is the identity on the common boundary. It and `rho` move points by at most `2 t*`, and `t* = 2 M k / (1 + q)`. So for given `B`, `B'` and `eps` we choose `k` so small that this step is 0-good up to `eps`.

**Lemma L.** Let `L` be a CAT(1) complex of spherical cells of dimension `m ≤ 3` whose links, and which itself, are spheres. For all `xi` and all but finitely many `theta < pi/2`, the closed ball around `xi` of radius `theta` and the complement of the open ball are discs.
*Proof.* Induction on `m`; `m = 1` is clear, since `L` is a circle of length at least `2 pi`. Let `m > 1`. Sections 1 to 4 can be repeated in `L`, with `xi` for `o`, at distances below `pi/2`: there distance functions are convex, critical points are isolated, `cosh` and `sinh` become `cos` and `sin` with the matching sign, and `c1, C2` are again positive constants. The links that occur have smaller dimension, so Lemma L is known for them. So all spheres around `xi` of a radius `theta < pi/2` at which there is no critical point are homeomorphic to the small ones, that is, to the link of `xi`, a sphere of dimension `m - 1`. Such a sphere is locally flat: let `x` be one of its points in a stratum `F`, and `y` in `F` near `x` with `∠_x(y, xi) < pi/2`. Along the segments to `y` the distance from `xi` decreases, for all starting points near `x`. So near `x` the sphere is a graph over an open set in the link of `y`. By Brown's theorems it has a collar on both sides, and both sides are discs. QED

## 4. Case T: `delta1 ≤ beta(z) < pi/2`
Here `F` is a surface or an edge. First divide the step into thin ones with supports so small that on each of them one direction `u` along `F` serves for both bodies. We consider one of these, near a point of `F` that we call `z` again.

Let `omega0 = omega(z)` and `f(s, t, omega) = -t cos min(pi, dist(omega0, omega))`. This is a function on the slice `C(L_F)`; it does not depend on `s`. Along geodesics to `o`, `f` decreases at a rate close to `sin beta(z)`, also behind `F`, where they run towards `F` first. Let `0 < k < k' < sin(beta(z))/4`, small, `b` much smaller, and define `N, N', B1, B2` as in case V, with this `f` and with `t` the distance from `F`. They are bodies, with a rate `c'` that depends on `beta(z)`.

*Outer steps.* All points with `t < b/2` are in `N` and in `N'`. So `B` and `B1` agree near `F`, and `B2` and `B'` agree near `F`. These steps are supported off `F`. If `F` is a surface, only regular points are left there. If `F` is an edge `e`, there are also surfaces `G` with `e` in their closure. Their points are not critical, because the bodies are pushable there, as we show now. So (G) for surfaces can be used, with the rate `c'`.

On `G` the coordinates are the position along `e` and `t`. As direction take the translation along `e`, plus a very small change of `t`, up or down. Its angle with `xi` is near `beta(z) < pi/2`. `B` and `B'` are pushable at `e` along `e`, at a positive rate, so they allow the small change. Let `theta1` be the distance in `L_e` from `omega0` to the direction of `G`; then `f = -t cos theta1` on `G`, and `f` does not change along `e`.
- On the boundary `f = -b + k t` we have `cos theta1 + k = b/t > 0`. So `f - k t = -(cos theta1 + k) t` decreases if `t` increases.
- On the boundary `f = b - k' t` we have `k' - cos theta1 = b/t > 0`. So `f + k' t = (k' - cos theta1) t` decreases if `t` decreases.

Both boundaries meet on `G` only if `cos theta1 = (k' - k)/2`. There are finitely many `G` at `e`, so this is avoided by the choice of `k`. The rates are stable for points near `G`, by semicontinuity of angles. The outer steps are divided by a thin chain `B_j` as in case V. The boundaries of `N` and `N'` need different directions, but they do not meet on `G`, and each of these directions also serves for `B_j`.

*The step `B1 ⊂ B2`.* Let `Q` be the region `-b + k t ≤ f ≤ b - k' t` in `C(L_F)`. On each ray `f` is linear in `t`, so `Q` is star-shaped around the apex. Its boundary consists of `D- = {f = -b + k t}`, over the ball `cos theta ≥ (k' - k)/2` in `L_F`, and `D+ = {f = b - k' t}`, over the rest. By Lemma L (after a small change of `k`) they are discs with the same boundary. So `Q` is homeomorphic to `D x [-1, 1]`, with `{p} x [-1, 1]` contracted to a point for `p` in `∂D`, where `D-` and `D+` are the two ends.

Write `F` near `z` as `F'' x (interval)`, the interval in the direction `u`. On each line in the direction `u`, with `s''` and `w` fixed, the points of `B` form a half line that starts at `sigma(s'', w)`, those of `B'` one that starts at `sigma'(s'', w) ≤ sigma(s'', w)`. Both functions are Lipschitz. Fix `(s'', p)` in `F'' x D` and write `sigma(v)`, `sigma'(v)` for `w = (p, v)`. The part of `B2 - B1` over `(s'', p)` lies in the curved rectangle `{(r, v) : sigma'(v) ≤ r ≤ sigma(v)}`. There

    ∂B2 is the arc  A2 = {(sigma'(v), v)}  followed by  {(r, 1) : sigma'(1) ≤ r ≤ sigma(1)},
    ∂B1 is the arc  A1 = {(r, -1) : sigma'(-1) ≤ r ≤ sigma(-1)}  followed by  {(sigma(v), v)}.

Both run from `(sigma'(-1), -1)` to `(sigma(1), 1)`. Let `W : D -> [0, 1]` be continuous and zero exactly on `∂D`, and let `e' > 0` be small. Measure the pieces with `v = 1` and `v = -1` by `|dr|` and the other two by `e' W(p) |dv|`. Map `A2` to `A1` proportionally to this measure.
- *Continuous, with continuous inverse, also where the rectangle degenerates.* If `sigma(±1) - sigma'(±1)` tend to 0 and `W(p)` does not, the map tends to `(sigma'(v), v) -> (sigma(v), v)`. This is the identity where `sigma = sigma'`, in particular outside the support of the step. If `W(p)` tends to 0, the points `(p, v)` with different `v` come together, and the map tends to the identity in `r`. If both tend to 0, the two arcs shrink to one point.
- *Error.* The two measures differ by `|(sigma - sigma')(1) - (sigma - sigma')(-1)| = O(diam Q)`. So a point changes its position `r` by at most `O(e' + diam Q)`, and `w` stays in `Q`. The diameter of `Q` is `O(b/k)`. A geodesic to `o` crosses the region in length `O(b / sin beta)`, because `f` decreases at a rate of about `sin beta`. So both `rho` and this homeomorphism move points by a distance that tends to 0 with `e'` and `b`.

So for given `B`, `B'` and `eps` we choose `k`, then `b` and `e'` so small that this step is 0-good up to `eps`. With the outer steps, the whole step is `delta`-good. This proves (G) in all cases: regular points; case V for critical points; case P if `beta < delta1`; case T otherwise. QED

## Where a mistake is most likely
1. Cases V and T: that the bodies are pushable at the strata around `z`, near them, and where two pieces of a boundary meet.
2. The order of the choices in (G): `delta, c`, then the neighbourhood, then `B, B', eps`, then `k, b`, then the chain, then the smaller `eps_j` of the outer steps.
3. Lemma L: that the whole text works in a CAT(1) sphere at distances below `pi/2`.

The Poincare conjecture and the approximation theorem for cell-like maps of 3-manifolds are not used.

## What Lean would need (guess, about 9,000 lines)
| Part | Content | Lines, guess |
|---|---|---|
| T1 | the universal cover as a complex of hyperbolic cells: product structure near strata, angles, first variation, critical points | 1,500 |
| T2 | Brown 1960: inverse limits along uniform limits of homeomorphisms | 600 |
| T3 | Schoenflies theorem and two-sided collars, for spheres of dimension at most 3 | 1,700 |
| T4 | Section 1: bodies, division, sum of the errors | 1,000 |
| T5 | case P | 500 |
| T6 | case V | 1,000 |
| T7 | case T | 1,300 |
| T8 | Lemma L: T4 to T7 once more in spherical complexes, best done together with them for both curvatures | 1,000 |
| T9 | the end: `groupTheorem` without hypothesis B | 400 |
