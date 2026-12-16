---
rg: 2
id: mf-with-traces-cyclic-hnn-proof
kind: route
title: Match equidistributed spectra in blocks and conjugate by independent random unitaries in the blocks
target: mf-with-traces-closed-under-cyclic-hnn-and-free-products
requires: []
---

Norms are operator norms, `tr` is the normalized trace, `Tr` the usual one, `||x||_2 = tr(x^* x)^(1/2)`. A *model sequence* of `G` is a sequence of maps `u_n : G -> U(d_n)` with `u_n(1) = 1`, `||u_n(g)u_n(h) - u_n(gh)|| -> 0` for all `g, h`, and
`tr u_n(g) -> 0` for all `g != 1`. It exists if and only if `G` is MF with traces. Replacing `u_n` by `u_n (tensor) 1_(k_n)` we may assume `d_n -> infinity`, and that two given groups have model sequences with the same `d_n`.

**Fact (Voiculescu; Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, Theorem 5.4.10).** Let `X_1^(n), ..., X_s^(n)` be matrices in `M_(N_n)` of norm at most 1 with a joint limit distribution, `N_n -> infinity`, and let `r_1, ..., r_m` be independent Haar unitaries in
`U(N_n)`. Then in probability the family `(r_1, ..., r_m)` is asymptotically free from `(X_i^(n))`, and converges to free Haar unitaries: for every noncommutative *-polynomial, the normalized trace of its value converges in probability to the value in the free product. The theorem quoted is for Hermitian matrices with bounded moments and gives almost sure convergence;
apply it to the real and imaginary parts of the `X_i^(n)`. Every subsequence has a further subsequence with strictly increasing `N_n`, and there the convergence is almost sure; so it holds in probability.

**Subgroups, finite direct products, unions of countable increasing chains.** Restriction; tensor products of models; the definition only concerns finite subsets.

**1. Free products.** Let `u_n, v_n` be model sequences of `G_1, G_2` with the same `d_n`, and let `r` be a Haar unitary in `U(d_n)`. Pass to a subsequence on which all *-moments of the countable family of matrices `u_n(g), v_n(h)` converge. By the fact there are,
for a further subsequence, choices of `r` such that `u_n(G_1)` and `r v_n(G_2) r^*` are asymptotically free: treat the first `n` words with error `1/n` at step `n`. In a norm ultraproduct of the `M_(d_n)` we get homomorphisms from `G_1` and from `G_2` to the unitary group, hence one from `G_1 * G_2`. A nontrivial element of the free product is conjugate to an element of a factor other than `1`, or to an alternating product of such elements; its trace is `0` in the first case by hypothesis and in the second by freeness.
So `G_1 * G_2` is MF with traces.

**2. HNN extensions.** Let `H = < G, t | t a t^-1 = b >`. It is enough to find, for every finite `F` in `G`, every finite set `R` of nonempty reduced words and every `eps > 0`, a map `phi : G -> U(D)` and `T` in `U(D)` such that `phi` satisfies the two conditions of the definition for `F` and `eps`,
`||T phi(a) T^* - phi(b)|| < eps`, and

`| tr( phi(g_0) T^(e_1) phi(g_1) T^(e_2) ... T^(e_k) phi(g_k) ) | < eps`

for every word `g_0 t^(e_1) g_1 ... t^(e_k) g_k` in `R`. Here `k >= 1`, `e_i = 1` or `-1`, and *reduced* means: if `e_i = 1` and `e_(i+1) = -1`, then `g_i` is not in `<a>`; if `e_i = -1` and `e_(i+1) = 1`, then `g_i` is not in `<b>`. Indeed, along an exhaustion such data give in a norm ultraproduct a homomorphism from `H` to the unitary group.
Every element of `H` other than `1` is an element of `G` other than `1` or is given by a reduced word with `k >= 1`, so its trace is `0`.

*Spectra.* Let `u_n` be a model sequence of `G`. Since `a` has infinite order, `tr(u_n(a)^k) -> 0` for all `k != 0`. So the eigenvalue distribution of `u_n(a)` tends to Haar measure on the circle. Write the eigenvalues as `exp(2 pi i x_l)` with `0 <= x_1 <= ... <= x_(d_n) < 1`. The distribution functions converge
uniformly, so `max_l |x_l - l/d_n| -> 0`. The same holds for `b`.

*Blocks.* Fix an integer `m > 8 pi/eps` and put `D = d_n m`, `phi = u_n (tensor) 1_m`. Order the `D` eigenvalues of `phi(a)` as before, and let `P_j` be the projection on the span of the eigenvectors with index in `((j-1)d_n, j d_n]`, for `j = 1, ..., m`. It has rank `d_n`. On this block the angles differ from `j/m` by at most
`1/m + o(1)`. Put `A = sum_j exp(2 pi i j/m) P_j`. Then `||phi(a) - A|| <= 2 pi/m + o(1)`. Define `P'_j` and `B` in the same way from `b`. Choose a unitary `c` with `c P_j c^* = P'_j` for all `j`.

*Random conjugator.* Let `r = sum_j r_j`, where the `r_j` are independent Haar unitaries of `P_j C^D`. Put `T = c r`. Then `T A T^* = B`, so `||T phi(a) T^* - phi(b)|| <= 4 pi/m + o(1) < eps` for large `n`.

*Traces on the blocks.* Claim: for fixed `m`, all `j`, and `g` in `G` outside `<a>`, `(1/d_n) Tr(P_j phi(g)) -> 0`; and for `g` outside `<b>`, `(1/d_n) Tr(P'_j phi(g)) -> 0`. Let `eta > 0`. The projection `P_j` differs from the spectral projection of `phi(a)` for the arc of angles `[(j-1)/m, j/m)` by an element of norm at most 1 whose rank is `o(D)`.
There is a trigonometric polynomial `p(z) = sum_k p_k z^k` that is `eta`-close to the indicator function of the arc in `L^2` of Haar measure. By equidistribution, `||P_j - p(phi(a))||_2 <= 2 eta` for large `n`. Also `tr(p(phi(a)) phi(g)) = sum_k p_k tr(phi(a)^k phi(g)) -> 0`: by asymptotic multiplicativity, also for negative powers, `phi(a)^k phi(g)` is close to `phi(a^k g)` in norm, and `a^k g != 1` for all `k`. So
`|tr(P_j phi(g))| <= 3 eta` for large `n`. Since `tr(P_j) = 1/m` is fixed, the claim follows.

*Traces of words.* Substitute `T = c r` and `T^-1 = r^* c^*` in a reduced word. We get `Y_0 r^(e_1) Y_1 r^(e_2) ... r^(e_k) Y_k`, where `Y_i` is `phi(g_i)`, multiplied on the left by `c^*` if `e_i = -1`, and on the right by `c` if `e_(i+1) = 1`. If `e_i = 1, e_(i+1) = -1`, then `Y_i = phi(g_i)` with `g_i` outside `<a>`. If
`e_i = -1, e_(i+1) = 1`, then `Y_i = c^* phi(g_i) c` with `g_i` outside `<b>`. So by the claim

`(1/d_n) Tr(P_j Y_i) -> 0` for all `j`, whenever `e_i = -e_(i+1)`.   (1)

Identify each `P_j C^D` with `C^(d_n)`. Then `r_j` becomes a Haar unitary in `U(d_n)`, and each `Y_i` becomes an `m x m` matrix of blocks `Y_i(j,j')` in `M_(d_n)` of norm at most 1. The trace of the word is `1/m` times the sum over `j_1, ..., j_k` of

`tr( X r_(j_1)^(e_1) Y_1(j_1,j_2) r_(j_2)^(e_2) ... Y_(k-1)(j_(k-1),j_k) r_(j_k)^(e_k) )`,  `X = (Y_k Y_0)(j_k, j_1)`.   (2)

There are `m^k` terms, with `m` and `k` fixed. Pass to a subsequence on which the blocks have a joint limit distribution. By the fact, the limit of (2) in probability is computed with free Haar unitaries `r_j` that are free from the blocks. Write each block as its trace plus a centered part and expand. In each term of the expansion, the scalar parts are taken out and neighbouring
powers of the `r_j` are multiplied. A product `r_j^(e_i) r_j^(e_(i+1))` with `e_i = -e_(i+1)` arises only from the scalar part of `Y_i(j,j)`, and this scalar tends to `0` by (1). In all other terms no cancellation occurs, so what is left is an alternating product of centered blocks and of nontrivial reduced words in the free Haar unitaries, with at least one such word. Its trace is `0` by freeness.
So the limit of (2) is `0`. For large `n` in the subsequence there is a choice of the `r_j` that works for all words in `R`. This proves 2.

**3. Amalgams.** Let `H = < G_1 * G_2, t | t a_1 t^-1 = a_2 >`. By 1 and 2 it is MF with traces. The subgroup generated by `t G_1 t^-1` and `G_2` is the amalgam of `G_1` and `G_2` with `a_1 = a_2`.
