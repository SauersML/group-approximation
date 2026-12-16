---
rg: 2
id: poisson-crossed-product-via-thinned-matrix-units
kind: route
title: Free compression gives approximate matrix units of small trace, and tensor powers turn them into the Poisson algebra
target: poisson-crossed-product-over-hyperlinear-embeddable
requires: []
---
**Conventions.** `tau` is the trace of the algebra in question, `|x|_1 = tau(|x|)`, `|x|_2 = tau(x* x)^(1/2)`, and `|x|` is also the operator norm where no index is written. *Embeddable* means embeddable, with the trace, into a tracial ultraproduct of matrix algebras. Finite tensor products of embeddable algebras are
embeddable. The crossed product `P x| H` contains `L(H)`, so `H` is hyperlinear, and `L(H * Z)`, the free product of `L(H)` and `L(Z)`, is embeddable. `C` denotes constants that do not depend on `t`.

**1. The model.** Let `Q` be the tensor product of `P x| H` and `L(H * Z)`. It is embeddable. For `k` in `H` put `U_k = u_k (x) u_k`. For `y` in `P` write `y` for `y (x) 1`. Let `0 < t < 1` and let `p` be a projection in `L(Z)` with `tau(p) = t`. For `g, h` in `H` put `v_(g,h) = 1 (x) u_g p u_h*`. Then

(1) `v_(g,h)* = v_(h,g)`, `U_k y v_(g,h) U_k* = beta_k(y) v_(kg,kh)`, `|v_(g,h)|_1 = t`, and `y` commutes with `v_(g,h)`.

For `w` in `H`, `w != 1`, freeness of `L(H)` and `L(Z)` gives

(2) `tau(p u_w) = 0`, `|p u_w p|_2 = t`, `|p u_w p|_1 <= t^(3/2)`.

Indeed `tau(p u_w) = tau(p) tau(u_w) = 0`. With `d = p - t` we have `tau(p u_w p u_w*) = t^2 + tau(d u_w d u_w*) = t^2`, since the last word is alternating with entries of trace zero. Finally `|p u_w p|_1 = |p (p u_w p)|_1 <= |p|_2 |p u_w p|_2 = t^(1/2) t`.

**2. The group.** Let `N` be the tensor product of `P` and `B(l^2(H))`, with the trace `Tr` given by `tau` and the usual trace, and let `e_(g,h)` be the matrix units. For finite `F` in `H` let `N_F` be the tensor product of `P` and `B(l^2(F))`. Let `A` be the group of unitaries `a` of `N` with `a - 1` in `N_F` for some finite `F`.
Write `a = 1 + sum x_(g,h) e_(g,h)`, a finite sum with `x_(g,h)` in `P`. The action `alpha = beta (x) Ad(lambda)` of `H` preserves `A`, and `alpha_k` takes `x e_(g,h)` to `beta_k(x) e_(kg,kh)`. For `a = 1 + sum x_(g,h) e_(g,h)` in `1 + N_F`, unitary or not, put

(3) `T(a) = 1 + sum x_(g,h) v_(g,h)` in `Q`.

By (1), `T(a)* = T(a*)` and `U_k T(a) U_k* = T(alpha_k(a))`. The norm of `T(a)` is at most `1 + sum |x_(g,h)|`.

**3. Traces.** For fixed `a_1, ..., a_m` in `A` and `k` in `H`, as `t -> 0`,

(4) `tau(T(a_1) ... T(a_m)) = 1 + t Tr(a_1 ... a_m - 1) + O(t^2)`, and `tau(T(a_1) ... T(a_m) U_k) = O(t)` if `k != 1`.

*Proof.* Expand the product. Every term other than 1 contains a factor `v`, so its 1-norm is at most `C t`. As `tau(U_k) = 0` for `k != 1`, this gives the second part. For the first part, let `x^(i)_(g,h)` be the coefficients of `a_i`. The terms other than 1 belong to nonempty sets `i_1 < ... < i_r` of indices and
pairs `(g_1,h_1), ..., (g_r,h_r)`. Such a term has the trace

`tau(x^(i_1)_(g_1,h_1) ... x^(i_r)_(g_r,h_r)) tau(p u_(w_1) p u_(w_2) ... p u_(w_r))`, with `w_j = h_j^(-1) g_(j+1)` and `g_(r+1) = g_1`.

If all `w_j = 1`, the second factor is `t`. The sum of these terms, over all index sets, is `t` times the sum of `Tr((a_(i_1) - 1) ... (a_(i_r) - 1))`, which is `t Tr(a_1 ... a_m - 1)`. If exactly one `w_j` is not 1, the second factor is `tau(p u_(w_j)) = 0` by (2). If two of them, `w_i` and `w_j`, are not 1, then, since `p = p^2`
and by the trace property, the second factor has the form `tau((p u_(w_i) p) c (p u_(w_j) p) c')` with contractions `c, c'`. By (2) it is at most `t^2` in absolute value. QED

**4. Unitaries.** For `a` in `A` the operator `T(a)` is close to a unitary. Write `x` for `a - 1` and `x'` for `a* - 1`. As `a* a = 1`, we have `x' + x + x' x = 0`. In `T(a)* T(a) - 1 = T(a*) T(a) - 1` the products `v_(g,h) v_(g',h')` with `h = g'` equal `v_(g,h')`, so together with the linear terms they cancel. What remains is

`D = sum over h != g' of x'_(g,h) x_(g',h') (1 (x) u_g (p u_(h^(-1) g') p) u_(h')*)`,

and `|D|_1 <= C t^(3/2)` by (2). In a finite von Neumann algebra `T(a) = V(a) |T(a)|` with a unitary `V(a)`; choose one. As `|s - 1| <= |s^2 - 1|` for `s >= 0`,

(5) `|T(a) - V(a)|_1 = | |T(a)| - 1 |_1 <= |D|_1 <= C t^(3/2)`.

Also `|T(a*) - V(a)*|_1 <= C t^(3/2)`.

Consider a fixed word in letters `V(a)`, `V(a)*` and `U_k`. Replace each `V(a)` by `T(a)` and each `V(a)*` by `T(a*)`. All factors are bounded, so by (5) the trace changes by `O(t^(3/2))`. Then move all `U_k` to the right, using `U_k T(a) U_k* = T(alpha_k(a))`, and apply (4). Let `(a, k)` be the value of the word in the semidirect
product `A x| H`, where `V(a)` stands for `a`. The trace of the word is `1 + t Tr(a - 1) + O(t^(3/2))` if `k = 1`, and `O(t)` if `k != 1`.

**5. Tensor powers.** Let `A_0` be a countable subgroup of `A` that is invariant under `H`, and let `F_0` be the free group on symbols for the elements of `A_0` and of `H`. For each integer `n >= 2` put `t = 1/n` and let `rho_n` be the homomorphism from `F_0` to the unitary group of the `n`-fold tensor power of `Q` that sends the symbols of `a` and `k`
to the `n`-fold tensor powers of `V(a)` and `U_k`. The trace of `rho_n(w)` is the `n`-th power of the trace computed in step 4. For `n -> infinity` it tends to

(6) `exp(Tr(a - 1))` if `w` has the value `(a, 1)`, and to `0` if `w` has the value `(a, k)` with `k != 1`.

This is the trace of `W(a) u_k` in the crossed product `Poi(N) x| H`. So the homomorphism from `F_0` to the ultraproduct of the tensor powers and the homomorphism from `F_0` to `Poi(N) x| H` have the same trace. Hence the von Neumann algebra generated by the elements `W(a)`, for `a` in `A_0`, and `u_k`, for `k` in `H`, embeds in a
tracial ultraproduct of embeddable algebras. It has separable predual, so it is embeddable.

**6. These elements generate.** The `N_F` have separable predual, so `A_0` can be chosen dense, for the 2-norm of `Tr`, in the unitaries of `1 + N_F` for each finite `F`. If `a_n -> a` in this sense, `|W(a_n) - W(a)|_2^2 = 2 - 2 Re exp(Tr(a_n* a - 1)) -> 0`. So the algebra generated by `W(A_0)` contains `W(A)`.

It remains to see that `W(A)` generates `Poi(N)`. First, for finite `F`, it generates `Poi(N_F)`. The components of `W(exp(i s z))`, for selfadjoint `z` in `N_F` and real `s`, are `exp(i s S_k(z))`, where `S_k(z)` is the sum of the `k` copies of `z` in the `k`-th tensor power. With `z = 1` this gives the projections onto
the summands. In the `k`-th summand we then get all `S_k(z)`, for all `z` in `N_F`. The algebra generated by them contains every symmetrized product `z_1 (x) ... (x) z_k`: `S_k(z_1) ... S_k(z_k)` is the sum of the symmetrized tensor and of symmetrized tensors with fewer nontrivial entries, and one argues by induction on the number of
nontrivial entries. These span a weakly dense subalgebra of the symmetric part.

Second, the union of the `Poi(N_F)` is weakly dense in `Poi(N)`. Let `e` be a projection of finite trace in `N` and `a` a unitary with `a - 1` in `eNe`. Write `a = exp(i x)` with `x` selfadjoint in `eNe`. Put `q_F = 1 (x) 1_F` and `a_F = exp(i q_F x q_F)`, which is in `A`. As `F` grows,
`q_F x q_F -> x` in the trace norm, because `x` has finite trace norm. By Duhamel's formula `|a_F - a|_1 <= |q_F x q_F - x|_1`, so `Tr(a_F* a - 1) = Tr(a_F* (a - a_F)) -> 0`. The projections `e` and `q_F` lie under a common projection `f` of finite trace, and in `Poi(fNf)` we get
`|W(a_F) - W(a)|_2^2 = 2 - 2 Re exp(Tr(a_F* a - 1)) -> 0`. QED

**7. The case of complex numbers.** For `P` the complex numbers `P x| H = L(H)`, which is embeddable if and only if `H` is hyperlinear. Conversely the crossed product contains `L(H)`, so if it is embeddable, `H` is hyperlinear. QED
