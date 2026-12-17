---
rg: 2
id: skew-operators-in-all-directions-give-transitivity-proof
kind: route
title: "Separation turns the condition on functionals into exact velocities, and Newton steps turn velocities into isometries"
target: skew-operators-in-all-directions-give-transitivity
requires: []
---

## Part 1

*Every direction is a velocity.* Fix `x` in `S` and `x*`. The set `C_x = {ax : a skew, |a| <= c}` is convex and symmetric. It is weakly compact, because the skew operators are closed in the weak operator topology and the balls of operators on a reflexive space are compact in it. Let `h` be in `ker x*` with `|h| <= 1`, and suppose `h` is not in `C_x`. Separate: there is a functional `f` with `f(h) > sup f(C_x)`. By reflexivity `f = |f| y*` with `y*` norming some `y` in `S`. By (K) `sup f(C_x) >= dist(f, R x*)`. But `f(h) = (f - r x*)(h) <= |f - r x*|` for every real `r`, so `f(h) <= dist(f, R x*)`. This is a contradiction. So every such `h` is `ax` with `a` skew and `|a| <= c`.

*Smoothness.* For this `a`, `exp(ta)x = x + th + O(t^2)` lies on `S`, uniformly. So `|x + th| <= 1 + K t^2` for all `x` in `S` and all `h` in `ker x*` with `|h| <= 1`. This is uniform smoothness of power type 2.

*Newton steps.* Let `x'` in `S` be near `x`. By smoothness `1 = |x'| <= 1 + x*(x'-x) + K'|x'-x|^2`, and `x*(x'-x) <= 0`. So `x' - x = h + O(|x'-x|^2)` with `h` in `ker x*`. Take a skew `a` with `ax = h` and `|a| <= c|h|`. Then `exp(a)x` has distance `O(|x'-x|^2)` from `x'`, and `|exp(a) - 1| <= C|x'-x|`. Repeat this from `exp(a)x`. The distances are squared each time, up to a constant, so the product of the exponentials converges in norm to an isometry that takes `x` to `x'`.

So the orbits are open. `S` is connected if the dimension is at least 2, and there is only one orbit. In dimension 1 there is nothing to prove.

## Part 2

Let `X` satisfy (K). By part 1 it is uniformly smooth, so norming functionals are unique and depend continuously on the point. Take a separable subspace that violates the parallelogram law. Close it under countably many skew operators: for a dense set of pairs `(x, y)` and every `m`, one operator that reaches the supremum in (K) up to `1/m`; repeat, and take the closure `Y`. It is separable, reflexive, not Hilbert, and invariant under all these operators.

Norming functionals of `Y` extend to norming functionals of `X`, so the restrictions of these operators to `Y` are skew. Restriction does not increase distances to `R x*`. So (K) holds in `Y` for a dense set of pairs. Both sides are continuous in `(x, y)`, uniformly over the operators with `|a| <= c`, so (K) holds in `Y` for all pairs.

## Part 3

Take an ultraproduct of the spaces `X_e` for `e -> 0`. By the common moduli it is uniformly convex and uniformly smooth, so it is reflexive. Its norming functionals are the ultraproducts of norming functionals, and the ultraproduct of the operators `a` is skew. So it satisfies (K) with `c = 1/k`. The defect `D` in the parallelogram law survives. By part 2 there is a separable space that is not Hilbert and satisfies (K), and by part 1 its isometries act transitively. QED
