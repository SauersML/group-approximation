---
rg: 2
id: local-rules-measure-what-finite-networks-can-imitate-proof
kind: route
title: Exchange the order of the traveller and the opponent, and use that the common part of two unimodular laws is unimodular and that the limits of finite graphs form a face
target: local-rules-measure-what-finite-networks-can-imitate
requires:
  - typical-infinite-networks-have-no-finite-models
  - a-local-rule-can-tell-infinite-from-finite
  - what-a-typical-infinite-network-looks-like
---

**Rules are functions.** Let `X` be the compact space of rooted connected graphs with degrees at most `d`. Average the answer of a local rule of radius `R` over the random numbers. What remains is the function `phi : X -> [0,1]`, "the probability of the answer `mu`, given the ball of radius `R`". It depends only on this ball. Conversely each such function comes from a rule. There are only finitely many balls of radius `R`, so `phi` is continuous. Let `Phi_R` be the set of these functions, and `Phi` the union of all `Phi_R`. For a law `nu` write `nu(phi)` for the integral. Then

    alpha = 1 - mu(phi),      beta = sup over finite H of mu_H(phi) = max over nu in S of nu(phi),

because the laws of finite graphs are dense in `S`, `S` is compact and `phi` is continuous.

**The common part.** For laws `mu`, `nu` on `X` let `mu ∧ nu = mu - (mu - nu)_+` be their minimum, and `|mu ∧ nu|` its total mass. It is symmetric in `mu` and `nu`.

## Theorem 1

**Step 1: `e(mu) = max over nu in S of |mu ∧ nu|`.** Put `F(phi, nu) = 1 - mu(phi) + nu(phi)` for `phi` in `Phi` and `nu` in `S`. `Phi` is convex, `S` is convex and compact, and `F` is affine in each variable and continuous in `nu`. So by the minimax theorem (K. Fan; M. Sion)

    e(mu) = inf_phi max_nu F(phi, nu) = max_nu inf_phi F(phi, nu).

For fixed `nu` we have `inf_phi F(phi, nu) = 1 - sup_phi (mu - nu)(phi)`. By the decomposition of Hahn and Jordan `(mu - nu)(psi) <= (mu - nu)_+(X)` for all measurable `psi : X -> [0,1]`, with equality for the indicator function of a positive set. The clopen sets "the ball of radius `R` is one of these" form an algebra that generates the Borel sets, so this indicator function can be approximated in `L^1(mu + nu)` by indicator functions in `Phi`. So the supremum over `Phi` is `(mu - nu)_+(X)`, and `inf_phi F(phi, nu) = 1 - (mu - nu)_+(X) = |mu ∧ nu|`.

**Step 2: this maximum is `s(mu)`.** If `mu = t mu_1 + (1-t) mu_2` with `mu_1` in `S`, then `mu >= t mu_1` and `mu_1 >= t mu_1`, so `|mu ∧ mu_1| >= t`.

Conversely let `nu` be in `S`, `lambda = mu ∧ nu` and `t = |lambda| > 0`. For a signed measure `sigma` on `X` let `sigma_L` be the measure on graphs with two marked vertices with `sigma_L(f) = int sum_x f(o, x) d sigma`, and `sigma_R` its image when the two vertices are exchanged. The mass transport principle says `sigma_L = sigma_R`. Taking the positive part commutes with both operations, so the positive part of a signed measure that satisfies the principle satisfies it too (paragraph "`U` is a simplex" in the proof of `typical-infinite-networks-have-no-finite-models`). So `(mu - nu)_+`, `(nu - mu)_+` and `lambda` satisfy it. If `t = 1`, then `lambda = mu = nu` is in `S`. If `t < 1`, then `lambda/t`, `(nu - mu)_+/(1-t)` and `(mu - nu)_+/(1-t)` are in `U`, and

    nu = t (lambda/t) + (1-t) (nu - mu)_+/(1-t),      mu = t (lambda/t) + (1-t) (mu - nu)_+/(1-t).

`S` is a face, and `nu` is in `S`. So the first equation gives `lambda/t` in `S`. The second one then shows that `t` is one of the numbers in the definition of `s(mu)`. So the maximum in Step 1 is the largest of these numbers, and in particular a largest one exists. (`t = 0` is always possible.)

**Step 3: ergodic components.** `U` is a metrizable simplex whose extreme points are the ergodic laws. Let `tau` be the unique probability measure on the ergodic laws with barycenter `mu`, and `p = tau(S)`. If `p > 0`, the barycenter `mu_1` of `tau` restricted to `S` and divided by `p` is in `S`, because `S` is closed and convex. So `s(mu) >= p`. Conversely let `mu = t mu_1 + (1-t) mu_2` with `mu_1` in `S`. By Theorem 1 of `typical-infinite-networks-have-no-finite-models` almost all ergodic components of `mu_1` are in `S`. By uniqueness `tau = t tau_1 + (1-t) tau_2` with the measures `tau_1`, `tau_2` of `mu_1`, `mu_2`. So `p >= t tau_1(S) = t`. ∎

## Corollary 2

An ergodic law is an extreme point of `U`, so `s(mu)` is 1 if `mu` is in `S` and 0 if not. If it is 1, then `e_R(mu) >= e(mu) = 1` for all `R`. If it is 0, then `e_R(mu)` tends to 0. ∎

## Theorem 3

*`e_R` is continuous on `U`.* `e_R(mu)` is the infimum over `phi` in `Phi_R` of `1 - mu(phi) + max_nu nu(phi)`. Each of these functions of `mu` changes at most by the sum of the changes of the probabilities of the finitely many balls of radius `R`. So the infimum does too.

*Mixtures with limits of finite graphs.* Let `mu' = t mu_0 + (1-t) mu` with `mu_0` in `S`, `mu` in `U` and `0 < t < 1`. Then `s(mu') >= t`, so `e_R(mu') >= e(mu') >= t` for all `R`.

*The dense set.* For `n >= 1` let `A_n` be the set of all `mu` in `U_i` with `e_R(mu) > eps(R)` for some `R >= n`. It is open in `U_i`, because each `e_R` is continuous. It is dense in `U_i`: let `mu` be in `U_i`, choose any `mu_0` in `S ∩ U_i`, for example the infinite path, and a small `t > 0`. Then `mu'` is in `U_i` and close to `mu`. As `eps(R)` tends to 0, there is an `R >= n` with `eps(R) < t <= e_R(mu')`. So `mu'` is in `A_n`.

By Theorem 3 of `typical-infinite-networks-have-no-finite-models` the ergodic laws are dense in `U_i`. The extreme points of a metrizable compact convex set are a `G_delta` set. By Theorem 4 there `U_i` without `S` is open and dense in `U_i`. By Baire's theorem the ergodic laws that are outside `S` and in all `A_n` are a dense `G_delta` set in `U_i`, and so in the set of the ergodic laws of `U_i`. For each of them `e_R(mu)` tends to 0 by Corollary 2, and `e_R(mu) > eps(R)` for infinitely many `R`. ∎

*Why not for all large `R` (remark by the referee `ref-uses-3`).* Let `O_1, O_2, ...` be a countable base of the topology of `U_i`, and choose an ergodic `mu_k` outside `S` in each `O_k`. Then `e_R(mu_k)` tends to 0 for each `k`. So there is a sequence `eps(R)` that tends to 0 and is larger than `e_R(mu_k)` for all `R >= R_k`, for every `k`. For this sequence the sets of all `mu` in `U_i` with `e_R(mu) < eps(R)` for some `R >= n` are open, and they contain all `mu_k`, so they are dense. So for a typical law `e_R(mu) < eps(R)` for infinitely many `R`.

## Theorem 4 (parts 1 and 3 by the referee `ref-uses-3`)

Let `P_R` be the set of the balls of radius `R` with positive probability under `mu`, and `c_R` the maximum of `nu(P_R)` over `nu` in `S`. The plain rule has `alpha = 0` and `beta = c_R`, so `e_R(mu) <= c_R`.

*Part 1.* In a finite graph `H` let `V_R` be the set of the vertices whose ball of radius `R` is in `P_R`. *Claim: if `v` is in `V_(R+r)` and `d(v,w) <= r`, then `w` is in `V_R`.* Let `C` be the ball of radius `R` around `w`. It is determined by the ball of radius `R + r` around `v`, which has positive probability at the root under `mu`. So with positive probability there is a vertex `x` at distance at most `r` from the root whose ball of radius `R` is isomorphic to `C`. Let the root send mass 1 to each such `x`. By mass transport the root also receives a positive amount on average. But it receives something only if its own ball of radius `R` is isomorphic to `C`. So `C` is in `P_R`.

Now we go on as in Theorem 1 of `a-local-rule-can-tell-infinite-from-finite`. Let `H'` be the graph induced on `V_R`. By the claim the ball of radius `r` around a vertex `v` of `V_(R+r)` is the same in `H'` as in `H`, and it is in `P_r`. So `|V_(R+r)| <= c_r |V_R|`. Hence `c_(R+r) <= c_R c_r`.

Suppose that `c_R = 1` for all `R`. Choose `nu_R` in `S` with `nu_R(P_R) = 1`, and let `nu` in `S` be a limit point. For `k <= R` a ball in `P_R` contains a ball in `P_k` with the same root, so `nu_R(P_k) = 1`. So `nu(P_k) = 1` for all `k`, and `nu` lives on the support of `mu`. This was excluded. So `c_r < 1` for some `r >= 1`, and `e_R(mu) <= c_R <= c_r^m` with `m` the integer part of `R/r`.

*Part 2.* Let `nu` in `S` live on the support of `mu`, and let `phi` in `Phi_R` have `alpha = 1 - mu(phi) = 0`. Then `phi = 1` on all balls in `P_R`, so `beta >= nu(phi) = 1`.

*Part 3.* Let the opponent draw the ball `C` of radius `R` around the root from `mu`, take this finite graph and choose a new root in it uniformly. This is a law in `S`, because it is a mixture of finitely many laws `mu_C`. The new root is the old one with probability at least `1/M_R`, and then the traveller sees `C`. So `beta >= mu(phi)/M_R`, and `alpha + beta >= 1 - mu(phi) (1 - 1/M_R) >= 1/M_R`.

*Finitely many kinds of places.* Let almost every graph drawn from `mu` be the same graph `X` up to the root, with finitely many orbits of vertices. By mass transport every orbit has positive probability at the root. Choose one vertex in each orbit. Let `(G, o)` be in the support of `mu`. For every `R` its ball of radius `R` is that of `(X, x)` for one of these finitely many `x`. One `x` works for infinitely many `R`, hence for all `R`. As the graphs are locally finite, `(G, o)` is isomorphic to `(X, x)`. A law in `S` on the support is therefore a unimodular law on the graph `X`, and there is only one such law, `mu`: mass transport between two orbits fixes the ratio of their probabilities. So if `mu` is not in `S`, we are in part 1.

*Part 4 (proof by `ga-nonsofic`).* By Theorem 1, point 1, of `what-a-typical-infinite-network-looks-like`, for a typical law in `U_i` every ball that occurs in some infinite connected graph with degrees at most `d` has positive probability at the root. So every infinite rooted graph with degrees at most `d` is in the support. A finite one is not: the ball that shows the whole graph has probability 0, because `mu` is in `U_i`. So every law in `S ∩ U_i`, for example that of the infinite path, lives on the support of `mu`, and part 2 applies. ∎

## Finite networks with larger degrees

The opponent gains nothing by using vertices with more than `d` neighbours if the rule looks one step further. Let `phi` be in `Phi_R`, and let the new rule of radius `R + 1` answer "finite" if a vertex at distance at most `R` has more than `d` neighbours, and use `phi` on the ball of radius `R` otherwise. Under `mu` nothing changes. In a finite graph `H` with any degrees let `H'` be the graph induced on the vertices with at most `d` neighbours. If the new rule can answer "`mu`" at `v`, then all vertices of the ball of radius `R` around `v` are in `H'`, and `v` has the same ball of radius `R` in `H'`. So the probability of the answer "`mu`" for `H` is at most `|H'|/|H|` times that for `H'`, or 0 if `H'` is empty. So the total errors for finite networks of any degrees lie between `e_R(mu)` and `e_(R-1)(mu)`. Theorem 1, Corollary 2 and Theorem 3 stay the same.
