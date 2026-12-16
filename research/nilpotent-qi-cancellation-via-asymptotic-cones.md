---
rg: 2
id: nilpotent-qi-cancellation-via-asymptotic-cones
kind: route
title: On asymptotic cones the Euclidean factor is preserved, so the G-part of a quasi-isometry has bilipschitz cones and is itself a quasi-isometry
target: nilpotent-qi-cancels-euclidean-factors
requires: []
---
Let `C_G`, `C_H` be the asymptotic cones, which are Carnot groups. We use product metrics. The cone of `G x R^m` is `C_G x R^m`. Let `f : G x R^m -> H x R^m` be a quasi-isometry.

**Step 1: the cones.** By Pansu's theorem `C_G x R^m` and `C_H x R^m` are isomorphic as graded groups. In both take the intersection of the center with the first layer. For `C_G x R^m` this is `R^m` by assumption. So for `C_H x R^m`, where it contains `R^m`, it has the same dimension and is `R^m` too. Every graded isomorphism maps the one to the other.

**Step 2: bilipschitz maps of the cones.** Let `F : C_G x R^m -> C_H x R^m` be a bilipschitz homeomorphism, and let `q` be the projection to `C_H`. Then `q(F(p,w))` does not depend on `w`, and `F_1(p) = q(F(p,0))` is a bilipschitz homeomorphism `C_G -> C_H` with a constant that depends only on that of `F`.

*Proof.* By Pansu's theorem `F` is differentiable almost everywhere, and the derivative is a graded isomorphism. Let `d` be in `R^m`. The derivative maps `d` into `R^m` by Step 1, so the derivative of `q o F` in the direction `d` is trivial. By Fubini this holds at almost every point of almost every line `t -> (p, w + td)`. On such a line `q o F` is a Lipschitz curve in `C_H` whose metric derivative is 0 almost everywhere, so it is constant.
By continuity it is constant on every such line. This is the first statement. `F_1` is Lipschitz. The same applied to `F^-1` gives a Lipschitz map `C_H -> C_G`, and the two are inverse to each other. QED

**Step 3: the map `f_1(g) = pr_H f(g,0)` is a quasi-isometry `G -> H`.** It is Lipschitz up to an additive constant. For `z_k` in `G` and `r_k -> infinity`, the maps `f`, seen from `(z_k,0)` at scale `r_k`, have a subsequence that converges to a bilipschitz homeomorphism `F` as in Step 2 with `F(1) = 1` (Pansu; the metrics of `G x R^m` and `H x R^m` at scale `r_k`, seen from any base points, converge to those of the cones). So `f_1`, seen from `z_k` at scale `r_k`, converges to `F_1`, uniformly on compact sets.

*Lower bound.* If there is none, there are `x_k, y_k` in `G` with `d(f_1(x_k), f_1(y_k)) <= d(x_k,y_k)/k - k`. Then `r_k = d(x_k,y_k) >= k^2`. Look from `z_k = x_k` at scale `r_k`. The points `y_k` converge, after passing to a subsequence, to a point `y` of `C_G` at distance 1 from 1, and `F_1(y) = 1 = F_1(1)`. This contradicts the injectivity of `F_1`.

*Coarsely onto.* If not, there are `h_k` in `H` whose distance `R_k` to `f_1(G)` tends to infinity. Take `z_k` in `G` with `d(h_k, f_1(z_k)) <= R_k + 1`, and look from `z_k` at scale `R_k`. The points `h_k` converge to a point `h` of `C_H`. Since `F_1` is onto, `h = F_1(p)`, so `d(h_k, f_1(G)) = o(R_k)`, a contradiction. QED

**Sources.** P. Pansu, Croissance des boules et des geodesiques fermees dans les nilvarietes, Ergodic Theory Dynam. Systems 3 (1983), for the cones; Metriques de Carnot-Caratheodory et quasiisometries des espaces symetriques de rang un, Ann. of Math. 129 (1989), for the derivative.
