---
rg: 2
id: local-group-systems-obstruct-rank-models-proof
kind: route
title: Tensor powers make every local group act almost regularly, and then a factorization of the identity has too small a rank
target: local-group-systems-obstruct-rank-models
requires: []
---

Notation: `W_v = x_v x_v^T`, `K_v = theta_v(A)`, and for `f` in `F` let `L_f = theta_v(i_(v,f)(Z/l))`, which does not depend on the choice of `v` in `f`.
Taking the sum of the second identity over all `f` gives `(l + 1)(-I_m) = 0` in `k`. So `p` divides `l + 1`, `p != l`, and `l^2 = 1` in `k`.

## Step 0. The factorization

Let `K` be a field that contains `k`. In `K[Gamma]` put `P_v = l^-2 sum_(u in K_v) u`, an idempotent, and `N_f = sum_(u in L_f) u`. For fixed `v` the groups
`L_f`, `f` containing `v`, are the `l + 1` subgroups of order `l` of `K_v`, and the sets `L_f \ {1}` partition `K_v \ {1}`. So `l^2 P_v = 1 + sum_(f containing v) (N_f - 1)`.
Let `U` be the `m x t` matrix with columns `-l^2 x_v P_v`, let `T` be the `t x m` matrix with rows `P_v x_v^T`, and `P = diag(P_v)`. Then `UP = U`,
`PT = T`, and

`UT = -sum_v W_v l^2 P_v = -sum_v W_v - sum_f (sum_(v in f) W_v)(N_f - 1) = I_m`.      (F)

## Step 1. Part 1

Suppose `Gamma` is linear sofic over a field `E` of characteristic `p`. Linear soficity passes to larger fields, so let `E` contain `k` and a primitive `l`-th
root of unity `zeta`. It also passes to subgroups, so let `Gamma` be countable. Then there are maps `Theta_n : Gamma -> GL_(d_n)(E)` and an
ultrafilter such that, for the limit `rk` of the normalized ranks, `rk(Theta(gh) - Theta(g)Theta(h)) = 0` for all `g, h`, and `rk(Theta(g) - 1) > 0` for
`g != 1`. Matrices modulo those with `rk = 0` form a ring, and `Theta` induces a unital homomorphism of `E[Gamma]` into it.

*Multiplicities.* For a character `a` in `A^ = Hom(A, Z/l)` let `P_v^a = l^-2 sum_(u in A) zeta^(-a(u)) theta_v(u)`. For fixed `v` these are orthogonal idempotents
with sum `1`, and `P_v^0 = P_v`. For orthogonal idempotents `e, f` of the quotient ring, `diag(e, f)` is the product of the column `(e, f)`, of `e + f`, and of the row `(e, f)`; so `rk(e) + rk(f) <= rk(e + f)`, and the
other inequality is clear. Hence `rk` is additive on them, and `q_v(a) = rk(Theta(P_v^a))` is a probability distribution on `A^`.

*Replace `Theta` by `Theta + 1`.* Take the direct sum of `Theta_n` with the trivial representation of the same dimension `d_n`. The new distribution is
`(q_v + delta_0)/2`. All properties above are kept. So assume `q_v(0) >= 1/2`. If `u != 0` in `A`, then
`Theta(theta_v(u)) - 1 = sum_a (zeta^(a(u)) - 1) Theta(P_v^a)` has positive rank, so `q_v(a) > 0` for some `a` with `a(u) != 0`.

*Tensor powers.* `Theta_n^(⊗r)` is again multiplicative up to `rk = 0`, because `rk(x⊗r - y⊗r) <= r rk(x - y)` for normalized ranks. Since
`P_v^a` for a tensor product of two such maps is the orthogonal sum of the `P_v^b ⊗ P_v^c` over `b + c = a`, and rank is multiplicative on
tensor products, the distribution of `Theta^(⊗r)` is the convolution power `q_v^(*r)`. For `u != 0` the complex number
`sum_a q_v(a) exp(2 pi i a(u)/l)` has modulus less than `1`, because `q_v(0) > 0` and `q_v(a) > 0` for some `a` with `a(u) != 0`. By Fourier inversion
`q_v^(*r)(0) -> 1/l^2` as `r` grows, for each of the finitely many `v`.

*Count.* Apply `Theta^(⊗r)` to (F). As `UT = U P T`, `m = rk(I_m) <= rk(P) = sum_v q_v^(*r)(0)`, with ranks of matrices normalized so that `rk(1) = 1`.
The right side tends to `t/l^2`, which is less than `m`. This is a contradiction. Sofic groups are linear sofic over every field (Arzhantseva and Paunescu, arXiv:1212.6780, proof of Corollary 7.8).

## Step 2. Part 2

If all `h theta_v` were injective, they would be a realization in `Delta`, against part 1. If `h : Gamma -> GL_n(E)` is a representation over any field,
then the images of the finitely many `theta_v(A)` generate a finitely generated linear group. It is residually finite by Malcev's theorem, hence sofic, and the
first statement applies to this group and the restriction of `h`.

## Step 3. Part 3

Let `K = k(zeta)`, a finite field, `<z>` cyclic of order `l`, and `H = Gamma x <z>`. Fix `v_*` in `V` and let `phi_v : K_v -> K_* = K_(v_*)` be
`theta_(v_*) theta_v^-1`. Because `t <= m l^2`, there are a map `s : V -> {1,...,m}` and characters `a_v : K_* -> Z/l` such that the pairs `(s(v), a_v)` are distinct.
Let `L` be the group obtained from `H` by adding letters `tau_v`, `v` in `V`, with

`tau_v (u z^r) tau_v^-1 = phi_v(u) z^(r + a_v(phi_v(u)))` for `u` in `K_v`, `r` in `Z/l`.

The right side defines an isomorphism `K_v x <z> -> K_* x <z>`. So `L` is an iterated HNN extension over finite subgroups, and `H` embeds in `L`. The case
`u = 1` shows that `z` is central in `L`. Put `e = l^-1 sum_r zeta^-r z^r`, a central idempotent of `K[L]` with `ez = zeta e`, and
`Q_a = l^-2 sum_(u in K_*) zeta^(a(u)) u`. The `Q_a` are orthogonal idempotents, and `tau_v e P_v tau_v^-1 = e Q_(a_v)`.

Let `C` be the `m x t` matrix with `C_(s,v) = tau_v e P_v` if `s = s(v)` and `0` otherwise, and `J` the `t x m` matrix with `J_(v,s) = e P_v tau_v^-1` if `s = s(v)` and `0`
otherwise. Then `JC = eP`: the entry at `(v,v)` is `e P_v`; the entry at `(v,w)` with `v != w` is zero if `s(v) != s(w)`, and otherwise it is
`e P_v tau_v^-1 tau_w e P_w = tau_v^-1 e Q_(a_v) Q_(a_w) tau_w = 0`. Put

`a = UJ + (1 - e) I_m`, `b = CT + (1 - e) I_m`.

All entries of `C` and `J` are multiples of `e`, so `ab = U e P T + (1 - e) I_m = I_m`. Also `J(ba - I_m)C = eP T U eP - eP = e(TU - P)`, with entries in
`K[H]`. Apply the ring homomorphism `K[H] -> K` that sends `Gamma` to `1` and `z` to `zeta`. It sends `e` and every `P_v` to `1`, `U` to `-X` and
`T` to `X^T`, where `X` has columns `x_v`. So `e(TU - P)` goes to `-X^T X - I_t`. As `m < t`, there is `y != 0` with `Xy = 0`, and this matrix sends `y` to `-y`. So `ba != I_m`.

Hence `K[L]` is not stably finite, for the finite field `K`. The matrix `b` gives a linear cellular automaton on `(K^m)^L` that has a left inverse and is not
surjective: if it were bijective, its one-sided inverse would be two-sided, and `ba = I_m`, because matrices over `K[L]` act faithfully. So `L` is not surjunctive.

## Step 4. Part 4

*From a realization.* Let `Gamma` be hyperlinear; it may be taken countable. It embeds in the unitary group of a tracial ultraproduct `M` of matrix algebras,
with `||g - 1||_2` bounded below by some `delta' > 0` for the finitely many `g != 1` in the `K_v`. The restriction to each `theta_v(A)` is a homomorphism from the
finite-dimensional algebra `C[A]` to `M`. It lifts to `*`-homomorphisms of `C[A]` into the matrix algebras along the ultrafilter, that is, to unitary representations `rho_v`.
Since `theta_v i_(v,f) = theta_w i_(w,f)`, the first inequality holds for every `eps` far enough along the ultrafilter, and the second with `delta = delta'/2`.

*To a realization.* Take `rho_v` for `eps = 1/n`, `n = 1, 2, ...`, and pass to a tracial ultraproduct `M`. The limits `rho_v : A -> U(M)` are homomorphisms, they agree on the shared
subgroups, and `||rho_v(a) - 1||_2 >= delta` for `a != 0`. So they are a realization in the subgroup that they generate, a countable subgroup of
`U(M)`, which is hyperlinear.
