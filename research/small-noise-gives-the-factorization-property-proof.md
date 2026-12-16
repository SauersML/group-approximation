---
rg: 2
id: small-noise-gives-the-factorization-property-proof
kind: route
title: "Take tensor powers, many more than 1/signal^2 and many fewer than 1/noise^2 of them: the noise is still small, and the trace of h is close to 0"
target: small-noise-gives-the-factorization-property
requires: []
---

Notation as on the claim page. Noise and signal are multiplied by `t` if `A` is replaced by `tA`, `t > 0`. So we may always assume `||A||_2 = 1`. Then, for a unitary operator `U`,

    noise(U)^2 = ||UAU^* - A||_2^2 = 2 - 2 tr(A UAU^*),        signal(U)^2 = 2 - 2 Re tr(A^2 U).        (*)

Moreover `UA - AU = (U-1)A - A(U-1)` and `||A(U-1)||_2 = ||(U^*-1)A||_2 = ||(1-U)A||_2`, so `noise <= 2 signal`.

## 1. One pair for finitely many elements

Let 2. of Theorem 1 hold, let `F` be a finite subset of `G` without 1, and `eps > 0`. For every `h in F` take a pair `(pi_h, A_h)` for `h`, `F` and `eps`, and multiply `A_h` by a number such that `signal(h) = 1`. For the direct sums `pi` and `A` we get `signal(h) >= 1` for all `h in F`, and `noise(g)^2 <= |F| eps^2` for all `g in F`. So, with another `eps`: *there is one pair `(pi, A)` with `noise(g) <= eps signal(h)` for all `g, h in F`, and all signals are positive.* In the same way, with disjoint unions, for Theorem 2.

## 2. Theorem 1

*From 2. to 1.* Let `F` be finite without 1 and `0 < eps < 1/4`. Take `(pi, A)` as in Section 1, with `||A||_2 = 1`, and let `sigma` be the smallest signal of the elements of `F`. By (*) `sigma <= 2`.

*Add a trivial representation.* Let `pi'` be the direct sum of `pi` and the trivial representation on a second copy of `H`, and let `A'` be the direct sum of `A` and `A`, divided by `sqrt(2)`. Then `||A'||_2 = 1`, and by (*)

    tr(A' pi'(g) A' pi'(g)^*) = 1 - noise(g)^2/4.

For `h in F` let `z = tr(A^2 pi(h))`. So `|z| <= 1` and `Re z = 1 - signal(h)^2/2`, and

    |tr(A'^2 pi'(h))|^2 = |1 + z|^2/4 <= (2 + 2 Re z)/4 = 1 - signal(h)^2/4 <= exp(-sigma^2/4).

*Take a tensor power.* Let `k` be the least integer with `k >= 1/(eps sigma^2)`. As `eps sigma^2 < 1`, `k <= 2/(eps sigma^2)`. Let `W` be the `k`-th tensor power of `pi'` and `B` that of `A'`. Then `B >= 0`, `||B||_2 = 1`, and for all `g, h in F`

    ||W(g) B W(g)^* - B||_2^2 = 2 - 2 (1 - noise(g)^2/4)^k <= k noise(g)^2/2 <= k eps^2 sigma^2/2 <= eps,
    |tr(B^2 W(h))| <= exp(-k sigma^2/8) <= exp(-1/(8 eps)).

So `rho = B^2` is a positive operator with trace 1, and `||W(g) rho W(g)^* - rho||_1 <= ||W(g) B W(g)^* - B||_2 ||W(g) B W(g)^* + B||_2 <= 2 eps^(1/2)`.

*The limit.* We do this for finite sets `F_i` that increase to `G - {1}` and `eps_i -> 0`. Let `W` be the direct sum of the representations `W_i` on `E_i`, and let `phi(T)` be the limit of `tr(rho_i P_i T P_i)` along a free ultrafilter, where `P_i` is the projection to `E_i`. This is a state on all bounded operators, it is invariant under conjugation by `W(g)` for all `g in G`, and `phi(W(h)) = 0` for all `h != 1`. By Theorem D of arXiv:2504.10988 (or Theorem 6.4.3 in the book of Brown and Ozawa) `G` has the factorization property. Groups with this property are hyperlinear.

*From 1. to 2.* By the same theorem there are a unitary representation `pi` and a state `phi` on all bounded operators, invariant under conjugation by `pi(G)`, with `phi(pi(h)) = 0` for `h != 1`. The state `phi` is a weak-* limit of states `tr(rho .)`. By the usual convexity argument (Day; Namioka) there are, for every finite `F` and `eps > 0`, positive `rho` with trace 1 such that `||pi(g) rho pi(g)^* - rho||_1 <= eps` and `|tr(rho pi(g))| <= eps` for all `g in F` other than 1. Let `A = rho^(1/2)`. By the inequality of Powers and Stormer `noise(g)^2 <= eps`, and by (*) `signal(h)^2 >= 2 - 2 eps`. []

## 3. Theorem 2

For a function `f >= 0` on `X` with finite support put `noise(g)^2 = sum_x |f(gx) - f(x)|^2`, and let `signal(h)^2` be the sum of `f(x)^2` over all `x` with `hx != x`.

*From 2. to 1.* Let `F` be finite without 1 and `0 < eps <= 1`. By Section 1 there is `(X, f)` with `noise(g)^2 <= eps signal(h)^2` for all `g, h in F`, and we may assume that the sum of `f^2` is 1. Let `sigma <= 1` be the smallest signal. So `mu = f^2` is a probability measure on `X`, the set of points that `h` moves has measure `signal(h)^2`, and the affinity of `mu` and its translate, the sum of `f(x) f(g^(-1)x)`, is `1 - noise(g)^2/2`.

Let `k` be the least integer with `k >= eps^(-1/2) sigma^(-2)`; so `k <= 2 eps^(-1/2) sigma^(-2)`. On `X^k` with the product measure `mu^k` a point is fixed by `h` only if all its `k` coordinates are. So for `g, h in F`

    mu^k(fixed points of h) = (1 - signal(h)^2)^k <= exp(-k sigma^2) <= exp(-eps^(-1/2)),
    ||g mu^k - mu^k||_1 <= 2 (2 - 2 (1 - noise(g)^2/2)^k)^(1/2) <= 2 k^(1/2) noise(g) <= 3 eps^(1/4),

since `||p - q||_1 <= 2 (2 - 2a)^(1/2)` for two probability measures with affinity `a`. A limit along an ultrafilter, for finite sets `F_i` that increase to `G - {1}` and `eps_i -> 0`, is an invariant mean on the disjoint union of the sets `X_i^(k_i)`, and the fixed points of every `h != 1` have mean 0. So `G` is sofic (Elek and Szabo, *Hyperlinearity, essentially free actions and L^2-invariants*, [arXiv:math/0408400](https://arxiv.org/abs/math/0408400)).

*From 1. to 2.* By the convexity argument there are functions `mu >= 0` on `X` with finite support and sum 1 such that `sum |mu(gx) - mu(x)| <= eps` for `g in F` and `mu({x : hx = x}) <= eps`. Take `f = mu^(1/2)` and use `|a^(1/2) - b^(1/2)|^2 <= |a - b|`.

*The factorization property.* On `l^2(X)`, with `A` the multiplication by `f`, condition 2. of Theorem 2 gives condition 2. of Theorem 1: `||[pi(g), A]||_2^2 = sum |f(gx) - f(x)|^2`, and `||(1 - pi(h))A||_2^2` is twice the sum of `f(x)^2` over all `x` with `hx != x`. []

*The example with tokens.* Let `G` be a countable group of permutations of the integers with bounded displacement, and let `f_n(x) = max(0, n - |x|)`. The sum of `f_n^2` is about `2n^3/3`. If `g` moves points by at most `R`, then `noise(g)^2 <= 2(n + R) R^2`. If `h` moves the point `x`, then `signal(h)^2 >= (n - |x|)^2`. So `noise(g)^2/signal(h)^2` tends to 0, and `G` is sofic. After division by the sum of `f_n^2` the square of the signal is at least about `1/n`, and the square of the noise at most about `1/n^2`; so any number of tokens that grows faster than `n` and slower than `n^2` is right.

## 4. Inaudible elements, and the corollary

An element `h` is inaudible if there are a finite set `F` and a constant `c` such that `signal(h) <= c max_(g in F) noise(g)` for all `pi` and `A`. The inaudible elements form a normal subgroup: for products use `1 - gh = (1 - g) + g(1 - h)`; for inverses `signal(h^(-1)) = signal(h)`; and for conjugates

    signal(x h x^(-1)) = ||(1 - h) x^(-1) A||_2 <= ||(1 - h) A x^(-1)||_2 + 2 ||[x^(-1), A]||_2 = signal(h) + 2 noise(x),

where we write `x` for `pi(x)`. By Theorem 1 `G` has the factorization property if and only if this subgroup is trivial.

*Corollary.* Let `G` be simple, generated by the finite set `S`, and without the factorization property. Then not every `h != 1` is audible, so the normal subgroup of the inaudible elements is `G`. So every `s in S` is inaudible, with a finite set `F_s` and a constant `c_s`. As `noise(gh) <= noise(g) + noise(h)` and `noise(g^(-1)) = noise(g)`, the noise of `g in F_s` is at most its word length times the maximum of the noise on `S`. []
