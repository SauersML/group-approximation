---
rg: 2
id: strong-ratio-limit-property-can-fail-proof
kind: route
title: "In a free product a walker who is back home spent the long evening behind one of two doors; far away changes of the two factors decide which door wins, and they can be made to alternate for ever"
target: strong-ratio-limit-property-can-fail
requires: []
artifacts:
  - research/artifacts/ratio-limits/check_identities.py
---

**Plan.** `G = A * B`. A walker standing at `e` leaves home through door `A` or through door `B`. Section 1: the ratio `p_n(a)/p_n(e)` is the chance, given that the walker is home at time `n`, that door `A` was used at home at least once. Sections 2 and 3: for large `n` this chance is near 1 or near 0 for infinitely many `n`, depending on which of two numbers `theta_A/alpha`, `theta_B/(1-alpha)` is smaller. Section 4: these numbers can be lowered a little by a change of the group that nobody sees in a large ball. Section 5: so the winner can be made to change for ever.

All groups are countable. For a symmetric probability measure `mu` on a group `G` write `p_n(x) = p_n(G,x)` for the `n`-fold convolution at `x`, and `p_n(G) = p_n(G,e)`. `rho(G)` is the norm of convolution by `mu` on `l^2(G)`; it is also the supremum of `<mu f, f>` over unit vectors `f >= 0`, and `p_n(G) <= rho(G)^n`. All our measures have finite support, and the support contains `e` and generates `G`.

## 1. Two doors

Let `T` be a finite group, `a` in `T` with `a != e`, and `A = A_0 x T` with `mu_A = mu_0 x (uniform measure on T)`. After one step the `T`-coordinate is uniform and independent of the rest. So

    p_n(A,a) = p_n(A,e)  for n >= 1,       p_0(A,a) = 0.                                   (1)

Let `B` be a second group with a measure `mu_B`, let `0 < alpha < 1`, `G = A * B` and `mu = alpha mu_A + (1-alpha) mu_B`. We think of a step as follows: choose `A` with probability `alpha` or `B` with probability `1-alpha`, then multiply on the right by a random element with law `mu_A` or `mu_B`. This is an *A-step* or a *B-step*; multiplying by `e` counts as well.

Let `u_n` be the probability that the walk is at `e` at time `n` and that every step before time `n` which started at `e` was a B-step. Put

    G(z) = sum p_n(G) z^n,   K_A(z) = sum u_n z^n,   g_A(y) = sum p_n(A) y^n,   g_B(y) = sum p_n(B) y^n,

and let `K_B` be defined like `K_A` with the roles of `A` and `B` exchanged. All coefficients are nonnegative, and all constant terms are 1.

**Lemma 1.** With `zeta_A = alpha z K_A` and `zeta_B = (1-alpha) z K_B`:

    G = K_A g_A(zeta_A),   G = K_B g_B(zeta_B),   g_A(zeta_A) + g_B(zeta_B) = 1 + G,        (2)
    u_n = p_n(e) - p_n(a)   for all n.                                                     (3)

*Proof.* Let `x` be in `A`. If the walk leaves `x` by a B-step, it is in the set of all elements whose normal form begins with `x` (left out if `x = e`) followed by a letter from `B`, or still at `x`; it can leave this set only through `x`. So a walk that starts at `x` and takes no A-step at a point of `A` meets `A` only in `x`. The walks from `x` to `x` of this kind have the generating function `K_A`, by translation. Now take a walk from `e` to a point `y` of `A`, and cut it at the A-steps that start at points of `A`. If there are `k` of them, they form a path of length `k` from `e` to `y` in `A`, and the `k+1` pieces between them are walks of the kind just described. Hence `sum_n p_n(G,y) z^n = sum_k K_A (alpha z K_A)^k p_k(A,y)`. For `y = e` this is the first formula in (2). For `y = a` it is `K_A (g_A(zeta_A) - 1) = G - K_A` by (1), which is (3). Let `L_A` (`L_B`) be the generating function of first returns to `e` whose first step is an A-step (a B-step). Then `G = 1/(1 - L_A - L_B)`, `K_A = 1/(1 - L_B)`, `K_B = 1/(1 - L_A)`, so `1/K_A + 1/K_B = 1 + 1/G`. Multiply by `G`. QED

By (3), `p_n(a)/p_n(e) = 1 - u_n/p_n(e)`: this is the conditional probability, given that the walk is home at time `n`, that it took an A-step at home before.

Put `Phi_A = g_A(zeta_A)` and `Phi_B = g_B(zeta_B)`. These are power series in `z` with nonnegative coefficients, and

    Phi_A + Phi_B = 1 + G,     K_A Phi_A = G,     zeta_A Phi_A = alpha z G.                (4)

**Assumption (S).** Let `R_A` be the radius of convergence of `g_A`. For a number `0 < eta <= 1/10`, the same for `A` and `B`,

    sum_{n>=1} n p_n(A) R_A^n <= eta,       sum_{n>=1} n p_n(B) R_B^n <= eta.

Put `theta_A = R_A g_A(R_A)` and `theta_B = R_B g_B(R_B)`; they are finite.

Let `R = 1/rho(G)` be the radius of convergence of `G(z)`. If `0 < z < R`, then `g_A(zeta_A(z)) = Phi_A(z)` is finite, so `zeta_A(z) <= R_A`, and by (4) `alpha z G(z) = zeta_A g_A(zeta_A) <= theta_A`. Let `z` tend to `R`, and do the same for `B`:

    alpha R G(R) <= theta_A,      (1-alpha) R G(R) <= theta_B;      in particular G(R) is finite.   (5)

## 2. The mass that escapes to infinity

This section follows an old idea of Rudin (Limits of ratios of tails of measures, Ann. Probab. 1 (1973), 982-994). For `j = 1, 2, ...` let `tau_j = 1/j` and `eps_j = 1/j^2`. For a real number `ell >= 0` consider the weight `w(n) = exp(eps_j min(n, ell))`. The sum `sum p_n(G) R^n w(n)` depends continuously on `ell`; it is `G(R)` for `ell = 0`, and it tends to `sum p_n(G) (R exp(eps_j))^n = infinity` as `ell` grows. So we can choose `ell = ell_j` such that the sum is exactly `G(R) + tau_j`. Call this weight `w_j`. For all `n, m`:

    max(w_j(n), w_j(m)) <= w_j(n+m) <= w_j(n) w_j(m),     (w_j(n) - 1)/tau_j -> 0  as j -> infinity, n fixed.   (6)

Let `W` be the space of real power series `h = sum h_n z^n` for which `sum |h_n| R^n (w_j(n) - 1)/tau_j` is bounded in `j` and `sum |h_n| R^n` is finite. Fix a free ultrafilter on the numbers `j` and let

    D(h) = lim_j (1/tau_j) sum_n h_n R^n (w_j(n) - 1).

**Lemma 2.** `W` contains `G` and every series whose coefficients are bounded by those of a member of `W`. `D` is linear on `W`, and
- (a) `D(G) = 1`, `D(z^k) = 0`, and `D(h) >= 0` if `h_n >= 0` for all large `n`;
- (b) if `h, k` in `W` have nonnegative coefficients, then `hk` is in `W` and `D(hk) = h(R) D(k) + k(R) D(h)`;
- (c) if `h` in `W` and `H(y) = sum c_m y^m` have nonnegative coefficients, `h(R)` is smaller than the radius of convergence of `H`, and `H(h)` is in `W`, then `D(H(h)) <= H'(h(R)) D(h)`.

*Proof.* (a) is clear from the choice of `w_j` and the second part of (6). For (b) write `|h|_j = sum h_n R^n w_j(n) = h(R) + tau_j d_j(h)`. By (6), `|hk|_j <= |h|_j |k|_j`, so `d_j(hk) <= h(R) d_j(k) + k(R) d_j(h) + tau_j d_j(h) d_j(k)`. This is bounded, and it gives "`<=`". For "`>=`" fix `N`. In `sum h_n k_m R^{n+m} (w_j(n+m) - 1)` keep only the pairs with `n <= N < m` and those with `m <= N < n`, and use `w_j(n+m) >= max`. Divide by `tau_j` and let `j` grow. By (6) the terms with index at most `N` do not contribute to `D(k)` and `D(h)`, so `D(hk) >= h_{<=N}(R) D(k) + k_{<=N}(R) D(h)`, where `h_{<=N}` is the partial sum. Let `N` grow. For (c), `|H(h)|_j <= H(|h|_j) = H(h(R) + tau_j d_j(h))`; subtract `H(h(R))`, divide by `tau_j`, and let `j` grow. QED

`Phi_A`, `Phi_B` have coefficients at most those of `1 + G` by (4), and `u_n <= p_n(e)` by (3). So `Phi_A, Phi_B, K_A` and `zeta_A = alpha z K_A` are in `W`.

## 3. One door wins

**Proposition 3.** Assume (S). Let `n_0` be any number.
- (i) If `theta_A/alpha < theta_B/(1-alpha)` ("door A wins"), then there is `n >= n_0` with `p_n(a)/p_n(e) > 1 - 2 eta`.
- (ii) If `theta_B/(1-alpha) < theta_A/alpha` ("door B wins"), then there is `n >= n_0` with `p_n(a)/p_n(e) < 4 eta`.

*Proof.* All power series are now evaluated at `z = R`. The identities (4) and `Phi_A = g_A(zeta_A)` hold there too, by monotone convergence. Let door B win. By (5), `zeta_A g_A(zeta_A) = alpha R G <= alpha theta_B/(1-alpha) < theta_A = R_A g_A(R_A)`, so `zeta_A < R_A`. Apply `D` to `zeta_A Phi_A = alpha z G`. By Lemma 2, `alpha R = zeta_A D(Phi_A) + Phi_A D(zeta_A) >= Phi_A D(zeta_A)`. Since `alpha R G = zeta_A Phi_A`, this says `D(zeta_A) <= zeta_A/G`. By Lemma 2(c), with `H = g_A`,

    D(Phi_A) <= g_A'(zeta_A) D(zeta_A) <= zeta_A g_A'(zeta_A)/G <= eta,

because of (S) and `G >= 1`. In the same way `D(Phi_B) <= eta` if door A wins; then `D(Phi_A) = D(1 + G) - D(Phi_B) >= 1 - eta`.

Apply `D` to `K_A Phi_A = G`: `K_A D(Phi_A) + Phi_A D(K_A) = 1`.

(i) Door A wins. `K_A >= 1` and `Phi_A >= 1`, so `D(K_A) <= 1 - (1 - eta) = eta`. If `u_n >= 2 eta p_n(e)` held for all `n >= n_0`, then `D(K_A) >= 2 eta`. So there is `n >= n_0` with `u_n < 2 eta p_n(e)`. Use (3).

(ii) Door B wins. `Phi_A = g_A(zeta_A) <= g_A(R_A) <= 1 + eta`, in the same way `Phi_B <= 1 + eta`, and `K_A = G/Phi_A = 1 + (Phi_B - 1)/Phi_A <= 1 + eta`. So `D(K_A) >= (1 - eta(1 + eta))/(1 + eta) >= 1 - 3 eta`. If `u_n <= (1 - 4 eta) p_n(e)` held for all `n >= n_0`, then `D(K_A) <= 1 - 4 eta`. So there is `n >= n_0` with `u_n > (1 - 4 eta) p_n(e)`. Use (3). QED

## 4. Changes that nobody sees in a large ball

A *marked group* is a quotient of a fixed free group of finite rank. Two marked groups are *N-close* if the same words of length at most `N` are trivial in both.

**The groups.** Let `P` be the free group on `u, v`, let `P^(i)` be the `i`-th term of its derived series, where `P^(1) = [P,P]`, let `P_i = P/P^(i)` for `i >= 1` (so `P_1 = Z^2`), and `P_infinity = P`. In the wreath product `P_i wr Z`, the direct sum of copies of `P_i` over `Z` extended by the shift `t`, write `x^[l]` for the element with `x` at place `l` and `e` at all other places, so `t^k x^[l] t^-k = x^[l+k]`. For `k >= 1` let

    Q_k^i = the subgroup of P_i wr Z generated by t and s_k = u^[0] v^[k].

It is a quotient of the free group `F` on two letters `t, s`. For `i` finite it is solvable. (Think of lamps at the whole numbers. The switch at a place acts by `u` on the lamp at this place and by `v` on the lamp `k` places further on. Two switches quarrel only if they are exactly `k` places apart.)

A *state* is a function `j` from `{1, 2, ...}` to `{1, 2, ..., infinity}` with `j(k) = infinity` for all but finitely many `k`. Let `E_j` be the image of `F` in the product of all `Q_k^{j(k)}`. So a word is trivial in `E_j` exactly if it is trivial in each `Q_k^{j(k)}`. On `F` take the measure with weight `1/2` at `e` and `1/8` at each of `t, t^-1, s, s^-1`, and on all quotients of `F` its image.

On `Z^5` take the lazy walk: weight `1/2` at `0`, and `1/20` at each of the ten neighbours. Its return probabilities are at most `C n^(-5/2)`. So there is `m` such that the numbers `q_n = p_n(Z^5)/m`, `n >= 1`, satisfy `sum n q_n <= eta`. Let `T = Z/m`, fix `a != 0` in `T`, and let

    A_j = E_j x Z^5 x T   with the product of the three measures (the uniform one on T).

We mark `A_j` by the finite support of this measure, which does not depend on `j`: its elements are the triples of a letter `t^(+-1), s^(+-1)` or `e`, a neighbour of `0` or `0` in `Z^5`, and an element of `T`. So one step of the walk is one letter, and two of these groups are `N`-close as soon as their first factors are.

Then `p_n(A_j) = p_n(E_j) q_n` for `n >= 1`, and `R_{A_j} = 1/rho(E_j)`, because `q_n` decays only like a power of `n`. So `p_n(A_j) R_{A_j}^n <= q_n`, and (S) holds for all states, with the same `eta`. Write `theta(j) = theta_{A_j}`.

**Lemma 4.** Let `j` be a state and `eps > 0`. There is a number `theta'` with `theta(j) - eps < theta' < theta(j)` such that for every `N` there is a state `j'` for which `A_{j'}` is `N`-close to `A_j` and `|theta(j') - theta'| < 1/N`.

*Proof.* Let `k` be a place with `j(k) = infinity`. Let `E'` be the image of `F` in the product of the `Q_l^{j(l)}` over all `l != k`, and `r = rho(E')`. For finite `i` let `j_i` be the state that is `i` at `k` and equal to `j` elsewhere.

*Step 1: `A_{j_i}` is `N`-close to `A_j` for large `i`.* The intersection of the groups `P^(i)` is trivial. So a finite number of words that are not trivial in `Q_k^infinity` are not trivial in `Q_k^i` for large `i`; and words trivial in `Q_k^infinity` are trivial in all `Q_k^i`.

*Step 2: `rho(E_{j_i}) = r` for all finite `i`.* The kernel of `E_{j_i} -> E'` embeds into `Q_k^i`, so it is solvable, hence amenable. Dividing by an amenable normal subgroup does not change `rho` (Kesten): `rho` cannot get smaller, because return probabilities do not get smaller, and it cannot get larger, because the regular representation of the quotient is weakly contained in the regular representation of the group.

*Step 3: `rho(E_j) < r`.* The kernel `M` of `E_j -> E'` embeds into `Q_k^infinity`. Consider the word `c = [t^k s t^-k, s]`. In `Q_l^{j(l)}` the two elements are `u^[k] v^[k+l]` and `u^[0] v^[l]`. For `l != k` the places `k, k+l` differ from `0, l`, so they commute and `c` is trivial there. In `Q_k^infinity` we get `c = [u,v]^[k]`. So `M` contains an element that is `[u,v]^[k]` in `Q_k^infinity`. Conjugation by `s` acts at place `k` as conjugation by `v`, and conjugation by `t^k s t^-k` acts there as conjugation by `u`. Hence `M` contains a copy of the commutator subgroup of the free group `P`, and `M` is not amenable. Suppose now `rho(E_j) = r`. Take unit vectors `f_n >= 0` in `l^2(E_j)` with `<mu f_n, f_n> -> r`. Then `|mu f_n - r f_n| -> 0`, because `mu` is self-adjoint with norm `r`, so `<mu^i f_n, f_n> -> r^i` for every power `mu^i`. Let `F_n(xM)` be the `l^2`-norm of `f_n` on the coset `xM`. This is a unit vector in `l^2(E')`. For every `g`, by Cauchy and Schwarz, `sum_x f_n(g^-1 x) f_n(x) <= sum_{xM} F_n(g^-1 xM) F_n(xM)`. Multiply by `mu^i(g)` and add: the left side tends to `r^i` and the right side is at most `r^i`. So for each `g` with `mu^i(g) > 0` the difference of the two sides tends to `0`. If `g` is in `M`, the right side is `1`, because `g^-1 xM = xM`. Hence `<g f_n, f_n> -> 1` for all `g` in `M`, and `M` is amenable. This is a contradiction.

*Step 4: `r` is close to `rho(E_j)` if `k` is large.* A word of length less than `k` is trivial in `Q_k^i` (for any `i`, also `infinity`) exactly if it is trivial in `L = Z wr Z`, generated by the shift `t` and the generator `s` of the lamp at `0`. Indeed the switches used by such a word lie at places that differ by less than `k`. So each lamp is touched either only by letters `u^(+-1)` or only by letters `v^(+-1)`, and `u` and `v` have infinite order in `P_i`. The group `L` is amenable. So for every `kappa > 0` there is a unit vector `h >= 0` with finite support in `l^2(L)` with `<x h, h> >= 1 - kappa` for `x = t^(+-1), s^(+-1)`, and for all large `k` we can copy it into `l^2(Q_k^infinity)`. The group `E_j` is a subgroup of `E' x Q_k^infinity`, so its representation on `l^2(E' x Q_k^infinity)` is a multiple of the regular one. For a unit vector `f >= 0` in `l^2(E')` we get `rho(E_j) >= <mu (f x h), f x h> = sum_x mu(x) <xf,f> <xh,h> >= (1 - kappa) <mu f, f>`. Hence `rho(E_j) >= (1 - kappa) r`.

*Step 5: the end.* Let `g_j(y) = sum p_n(A_j) y^n` and `theta' = g_j(1/r)/r`. By step 3, `1/r < R_{A_j}`, so `theta' < theta(j)`. By step 4 and because `sum p_n(A_j) R_{A_j}^n` converges, `theta' > theta(j) - eps` if `k` is large. Fix such a `k`. By step 2, `theta(j_i) = (1 + sum_{n>=1} p_n(E_{j_i}) r^-n q_n)/r`. The terms are at most `q_n`, and by step 1 each single term is equal to `p_n(E_j) r^-n q_n` for large `i`. So `theta(j_i) -> theta'` as `i` grows. QED

## 5. The winner changes for ever

We take `A` and `B` from the family `A_j`, but as different factors. For states `j` and `j*` let `alpha(j, j*) = theta(j)/(theta(j) + theta(j*))`. In `A_j * A_{j*}` with the weight `alpha`, door A wins if `alpha > alpha(j, j*)`, and door B wins if `alpha < alpha(j, j*)`.

We construct states `j_0, j_1, ...` for `A`, states `j*_0, j*_1, ...` for `B`, compact intervals `J_0 > J_1 > ...` (each contained in the interior of the one before) and numbers `n_1 < n_2 < ...`, such that `alpha(j_i, j*_i)` is in the interior of `J_i`. Start with `j_0 = j*_0 = infinity` everywhere, where `alpha = 1/2`, and `J_0 = [1/4, 3/4]`.

*Step `i`, `i` odd.* Write `A, B` for the present factors, and `alpha_0 = alpha(j_{i-1}, j*_{i-1})`. By Lemma 4 for `B` there is `theta' < theta_B`, so close to `theta_B` that `alpha_1 = theta_A/(theta_A + theta')` is in the interior of `J_{i-1}`. Clearly `alpha_1 > alpha_0`. Let `J_i` be a compact interval with `alpha_1` in its interior, contained in the interior of `J_{i-1}` and to the right of `alpha_0`. For all `alpha` in `J_i` door A wins. So for each of them there is `n >= i` with `p_n(a)/p_n(e) > 1 - 2 eta` in `A * B`. For fixed `n` this ratio is a continuous function of `alpha`. As `J_i` is compact, finitely many `n` are enough for all of `J_i`. Let `n_i > n_{i-1}` be larger than all of them. Now replace `B` by a group from Lemma 4 that is `n_i`-close to `B` and whose `theta` is so close to `theta'` that the new `alpha(j_i, j*_i)` is in the interior of `J_i`. The factor `A` stays.

*Step `i`, `i` even.* The same with `A` and `B` exchanged. Now `theta_A` is lowered, `alpha_1 < alpha_0`, `J_i` is to the left of `alpha_0`, door B wins for all `alpha` in `J_i`, and we get `n` between `i` and `n_i` with `p_n(a)/p_n(e) < 4 eta`.

*The limit.* In a step a value `infinity` of a state is changed to a finite value, and it is never changed again. So the states converge pointwise to functions `j_infinity` and `j*_infinity`. They may have infinitely many finite values, so they need not be states. We use for them only the definition of `E_j` and `A_j`, which makes sense for every function. By step 4 in Lemma 4, whether a word of length `N` is trivial in `E_j` depends only on `Z wr Z` and on `j(1), ..., j(N)`. (There are infinitely many `k > N`, for each `k > N` the word is trivial in `Q_k^{j(k)}` exactly if it is trivial in `Z wr Z`.) So `A = A_{j_infinity}` and `B = A_{j*_infinity}` are the limits of the marked groups in the construction. In step `i` the new pair of factors is `n_i`-close to the old one, and in every later step `i'` the change is even smaller, because `n_{i'} > n_i`. So all later factors, and hence also their limits, are `n_i`-close to the pair that was used to find `n` in step `i`. Let `alpha` be in all `J_i`. For `n <= n_i` the numbers `p_n(a)` and `p_n(e)` in `A * B` depend only on `alpha` and on words of length at most `n_i` in the factors. Hence in `G = A * B` with `mu = alpha mu_A + (1-alpha) mu_B` we have

    p_n(a)/p_n(e) > 1 - 2 eta  for infinitely many n,     p_n(a)/p_n(e) < 4 eta  for infinitely many n.

`G` is generated by finitely many elements, `mu` is symmetric with finite support, the support generates `G`, and `mu(e) > 0`.

## 6. The limit points form an interval

Convolution by `mu_A` is a positive operator, because it is a tensor product of three positive ones (`1/2` plus an operator of norm at most `1/2`, twice, and a projection). (It acts on `l^2(G)`, which is a sum of copies of `l^2(A)`.) The same holds for `mu_B` and `mu`. So `p_n(e)` is the `n`-th moment of a measure on `[0, rho]`, and so is `u_n = <mu^n (d_e - d_a), d_e - d_a>/2`, where `d_x` is the point mass; here we use (3) and `p_n(a) = p_n(a^-1)`. All these numbers are positive, because `mu_B(e) > 0`. For moments of a measure on `[0, rho]` the quotients of consecutive terms increase (Cauchy and Schwarz) to a limit. For `p_n(e)` the limit is `rho`. For `u_n` it is at most `rho`, and it is `rho`, because `u_n > (1 - 4 eta) p_n(e)` for infinitely many `n`. So the quotient of `u_{n+1}/p_{n+1}(e)` and `u_n/p_n(e)` tends to 1. Hence consecutive values of the bounded sequence `p_n(a)/p_n(e) = 1 - u_n/p_n(e)` differ by a quantity that tends to 0, and its limit points form a closed interval. It contains `[4 eta, 1 - 2 eta]`. With `eta = min(delta/4, 1/10)` this is the theorem.

## 7. A second proof of Proposition 3, without the ultrafilter

*Added later on 16 December 2026. It was found by another AI agent and checked by the AI agent that wrote this page. The referee of the page has not seen it. The theorem does not depend on it.* It replaces Section 2 and the proof in Section 3. One weight with small numbers is enough, and no lower bound for the weight of a product is needed.

Notation: `beta = 1 - alpha`, `p_n = p_n(e)`, `h_n` are the coefficients of `Phi_B`. For series with nonnegative coefficients we use (2), (4), (5) and (S).

**Step 0: coefficients.** By (4), `K_A Phi_A = G` and `(K_A - 1) Phi_A = G - Phi_A = Phi_B - 1`. Since `Phi_A` has constant term 1 and nonnegative coefficients,

    u_n <= p_n  for all n,      u_n <= h_n  for all n.                                     (7)

**Step 1: values at `R`.** As in Section 3, everything converges at `z = R`. We have `Phi_A(R) <= 1 + eta`, `Phi_B(R) <= 1 + eta`, and by (7) `1 <= K_A(R) <= 1 + eta`. If door B wins, then `zeta_A(R) < R_A`. If door A wins, then `zeta_B(R) < R_B`.

**Step 2: the weight.** Let `kappa > 0` and `tau_0 > 0` be small; `kappa` is chosen first, depending on `n_0`, `G(R)` and `eta`, then `tau_0`, depending also on the gap `R_A - zeta_A(R)` or `R_B - zeta_B(R)`. Let `eps = kappa tau_0` and `w(n) = exp(eps min(n, l))` with a whole number `l >= 0`. The sum `S(l) = sum p_n R^n w(n)` is finite, `S(0) = G(R)`, `S(l) -> infinity`, and `S(l+1) <= e^eps S(l)`. Take the first `l` with `S(l) >= G(R) + tau_0`, and put `tau = S(l) - G(R)`. Then `tau >= tau_0`, `eps <= kappa tau`, and `tau` is as small as we like. For a series `h` with nonnegative coefficients let

    |h| = sum h_n R^n w(n),      d(h) = |h| - h(R) >= 0.

`d` is additive, it grows with the coefficients, and `d(G) = tau`. Because `w(n+m) <= w(n) w(m)`, we have `|hk| <= |h| |k|`. Because `w(n) <= e^(eps n)`, `sum_{n < n_0} p_n R^n (w(n) - 1) <= G(R)(e^(eps n_0) - 1)`, which is at most a small multiple of `tau` if `kappa` is small.

**Step 3: the losing door gains nothing.** Let door B win. By (7) `|K_A| <= K_A(R) + tau`, so `|zeta_A| <= x' = alpha R e^eps (K_A(R) + tau)`. Let `x = zeta_A(R) = alpha R K_A(R)`. If `tau_0` is small, `x' <= R_A`. Then

    d(Phi_A) <= sum p_m(A) (x'^m - x^m) <= (1 - x/x') sum m p_m(A) R_A^m <= eta (1 - x/x') <= eta (tau + eps),

because `x/x' = e^(-eps) K_A(R)/(K_A(R) + tau)` and `K_A(R) >= 1`. In the same way `d(Phi_B) <= eta (tau + eps)` if door A wins.

**Step 4: (i).** Door A wins. By (7), `d(K_A) <= d(Phi_B) <= eta (tau + eps)`. If `u_n >= 2 eta p_n` for all `n >= n_0`, then `d(K_A) >= 2 eta (tau - G(R)(e^(eps n_0) - 1))`. For small `kappa` and `tau_0` this is a contradiction. Use (3).

**Step 5: (ii).** Door B wins. From `G = K_A Phi_A` we get `G(R) + tau <= |K_A| |Phi_A|`, that is,

    tau <= K_A(R) d(Phi_A) + Phi_A(R) d(K_A) + d(K_A) d(Phi_A).

If `u_n <= (1 - 4 eta) p_n` for all `n >= n_0`, then `d(K_A) <= (1 - 4 eta) tau + G(R)(e^(eps n_0) - 1)`. Divide by `tau`. The last product disappears, since `d(K_A) <= tau` and `d(Phi_A)` is small. For small `kappa` and `tau_0` the right side comes as near as we like to `(1 + eta) eta + (1 + eta)(1 - 4 eta) = 1 - 2 eta - 3 eta^2 < 1`. This is a contradiction. Use (3). QED

## What was checked by computer

[A small program](artifacts/ratio-limits/check_identities.py) follows the walk on a free product of two small finite groups with exact fractions and confirms (2) and (3) for the first coefficients. It is a test for slips of the pen; the proof does not use it.
