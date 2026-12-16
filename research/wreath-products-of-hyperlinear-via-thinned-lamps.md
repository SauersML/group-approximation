---
rg: 2
id: wreath-products-of-hyperlinear-via-thinned-lamps
kind: route
title: Cut each lamp to a small free projection and take tensor powers, so that lamps at different places commute in the limit
target: wreath-products-of-hyperlinear-are-hyperlinear
requires: []
---
**Conventions.** All groups are countable. `tau` is the trace, `|x|_2 = tau(x* x)^(1/2)`, and `|x|` is the operator norm. For a group `G`,
`L(G)` is its von Neumann algebra with canonical unitaries `u_g` and `tau(u_g) = 0` for `g != 1`. A tracial von Neumann algebra with
separable predual is *embeddable* if it embeds, preserving the trace, into a tracial ultraproduct of matrix algebras (equivalently, into an
ultrapower of the hyperfinite II_1 factor). `G` is hyperlinear if and only if `L(G)` is embeddable (Radulescu; Ozawa; see Pestov,
https://arxiv.org/abs/0804.3968, Theorem 8.5). Tensor products of two embeddable algebras are embeddable.

**0. Reductions.** Suppose first that `H` acts transitively, so `X = H/K` for a subgroup `K`. Put

`Lambda = H *_K (K x Z)`.

If `H` is hyperlinear and `K` is amenable, `Lambda` is hyperlinear: `L(Lambda)` is the amalgamated free product of `L(H)` and `L(K x Z)` over `L(K)`, both factors
are embeddable, and `L(K)` is hyperfinite, so Corollary 4.5 of Brown--Dykema--Jung (https://arxiv.org/abs/math/0609080) applies. For
`K = 1` this is the free product of `H` and `Z`. From here on only the hyperlinearity of `Lambda` and `A` is used, which is the hypothesis of the
general statement. The case of several orbits is step 5.

Let `N` be the tensor product of `L(Lambda)` and `L(A)`. It is embeddable. We write `u_g` for `g` in `Lambda` and `u_a` for `a` in `A` also for their images in `N`. So
`u_a` commutes with every `u_g`, and `tau(y u_a) = tau(y) tau(u_a)` for `y` in `L(Lambda)`.

**1. Small projections at different places.** Let `0 < t < 1`. As `L(Z)` is diffuse, it contains a projection `p` with `tau(p) = t`. It commutes with `u_k` for `k`
in `K`. For `x = gK` in `X` put `p_x = u_g p u_g*`; this depends only on `x`. Then

(1) `tau(p_x p_y) = t^2` for `x != y`.

*Proof.* We may take `p_x = p` and `p_y = u_h p u_h*` with `h` in `H` but not in `K`. Let `E` be the trace-preserving conditional expectation of `L(Lambda)` onto `L(K)`. In `L(K x Z)`,
the tensor product of `L(K)` and `L(Z)`, we have `E(p) = t`. Put `d = p - t`, so `E(d) = 0`. Also `E(u_h) = E(u_h*) = 0`. So `d u_h d u_h*` is an alternating product of elements
with expectation zero, and its trace is zero by freeness with amalgamation. As `tau(d) = 0`, this gives `tau(p u_h p u_h*) = t^2`. QED

**2. Thinned lamps.** For `a` in `A` and `x` in `X` put

(2) `b_x(a) = p_x u_a + (1 - p_x) = 1 + p_x (u_a - 1)`.

For fixed `x` this is a homomorphism from `A` to the unitary group of `N`, and `u_h b_x(a) u_h* = b_(hx)(a)` for `h` in `H`. In particular, for the base point `o = K` of `X`, the unitaries `b_o(a)` commute
with `u_k` for `k` in `K`. Let `G = H *_K (K x A)`. By the universal property there is a homomorphism `rho_t : G -> U(N)` with `rho_t(h) = u_h` and `rho_t(a) = b_o(a)`.

Let `W = A wr_X H`. There is a homomorphism `pi : G -> W` that is the identity on `H` and sends `a` in `A` to the element of `A^(X)` with value `a` at `o`. It exists because `K` fixes `o`, and it is onto.
For `x = gK` in `X` put `a^x = g a g^(-1)` in `G`. This depends only on `x`, because `a` commutes with `K`. Then `pi(a^x)` is the lamp `a` at the place `x`, and `rho_t(a^x) = b_x(a)`.

**3. The trace of `rho_t`.** Let `w` be in `G` and `pi(w) = (f, h)` with `f` in `A^(X)` and `h` in `H`. Let `s` be the number of `x` with `f(x) != 1`. Then, for fixed `w` and `t -> 0`,

(3) `tau(rho_t(w)) = O(t^(1/2))` if `h != 1`, and `tau(rho_t(w)) = 1 - s t + O(t^(3/2))` if `h = 1`.

*Proof.* Moving the letters from `H` to the right, write `w = a_1^(x_1) ... a_m^(x_m) h`, where the upper index is the place. Then `f(x)` is the product, in order, of the `a_i`
with `x_i = x`. Put `c_i = p_(x_i) (u_(a_i) - 1)`. Then

(4) `|c_i| <= 2` and `|c_i|_2 <= 2 t^(1/2)`,

and `rho_t(w) = (1 + c_1) ... (1 + c_m) u_h`.

*Case `h != 1`.* Each `1 + c_i` is unitary and is at distance at most `2 t^(1/2)` from 1 in `|.|_2`. So `|tau(rho_t(w)) - tau(u_h)| <= 2 m t^(1/2)`, and `tau(u_h) = 0`.

*Case `h = 1`.* Expand: `rho_t(w) = 1 + sum of c_I`, over the nonempty sets `I` of indices, where `c_I` is the product of the `c_i` with `i` in `I`, in order.

- *All places in `I` equal to one `x`.* The sum of these `c_I` for a fixed `x` is the product, in order, of the `b_x(a_i)` over all `i` with `x_i = x`, minus 1. As `b_x` is a homomorphism, this is
  `b_x(f(x)) - 1 = p_x (u_(f(x)) - 1)`. Its trace is `t (tau(u_(f(x))) - 1)`, which is `-t` if `f(x) != 1` and `0` if not. Together these terms contribute `-s t`.
- *`I = {i, j}` with `x_i != x_j`.* Here `c_i c_j = p_(x_i) p_(x_j) (u_(a_i) - 1)(u_(a_j) - 1)`, so by (1) `|tau(c_i c_j)| <= 4 t^2`.
- *`I` has at least three elements and at least two places.* In the cyclic order of `I` there are two neighbours `i, j`, in this order, with `x_i != x_j`. By the trace property, `tau(c_I) = tau(c_i c_j r)`, where `r` is
  the product of the remaining factors, at least one. By (4), `|r|_2 <= 2^m t^(1/2)`. By (1), `|p_(x_i) p_(x_j)|_2^2 = tau(p_(x_i) p_(x_j)) = t^2`, so `|c_i c_j|_2 <= 4t`. Hence
  `|tau(c_I)| <= |c_i c_j|_2 |r|_2 <= 2^(m+2) t^(3/2)`.

There are at most `2^m` sets `I`, which gives (3). QED

**4. Tensor powers.** Let `lambda > 0`, let `k > lambda` be an integer, and put `t = lambda/k`. The map `w -> rho_t(w) (x) ... (x) rho_t(w)`, with `k` factors, is a homomorphism from `G` to the unitary
group of the `k`-th tensor power of `N`. Its trace at `w` is `tau(rho_t(w))^k`. By (3), for `k -> infinity` this tends to `0` if `h != 1`, and to `exp(-lambda s)` if `h = 1`. Now let
`lambda -> infinity`. The limit is `1` if `h = 1` and `s = 0`, that is, if `pi(w) = 1`, and it is `0` for all other `w`.

As `G` is countable, there are therefore homomorphisms `sigma_n : G -> U(M_n)`, each `M_n` a tensor power of `N`, such that `tau(sigma_n(w))` tends to `1` if `pi(w) = 1` and to `0` if not. Let `sigma` be the
homomorphism they define into the unitary group of the tracial ultraproduct of the `M_n`. If `pi(w) = 1`, then `|sigma(w) - 1|_2^2 = 2 - 2 Re tau(sigma(w)) = 0`. So `sigma` factors through `W`, and the
resulting homomorphism of `W` has trace `0` at every element other than `1`. So it extends to a trace-preserving embedding of `L(W)`. Each `M_n` is embeddable, so the traces of words can be approximated by those of unitary
matrices, and `L(W)` is embeddable. So `W` is hyperlinear.

**5. Several orbits.** Let `X` be the disjoint union of finitely many orbits `X_1, ..., X_r`. Then `(f, h) -> ((f|X_1, h), ..., (f|X_r, h))` is an injective homomorphism from `A wr_X H` to the direct product of the groups
`A wr_(X_i) H`. These are hyperlinear by steps 0 to 4, and hyperlinearity passes to finite direct products and to subgroups. If there are infinitely many orbits, `A wr_X H` is the increasing union of the subgroups that belong to
finitely many orbits, and hyperlinearity passes to increasing unions. If `X` is empty there is nothing to prove.

**6. The converse for the regular action.** `A` and `H` are subgroups of `A wr H`. QED
