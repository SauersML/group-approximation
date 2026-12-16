---
rg: 2
id: deep-trivial-symplectic-root-words-commute-proof
kind: route
title: Split Z/M at q; use Lavrenov's centrality on the part prime to q and a Gauss decomposition in Sp_2g where q is nilpotent
target: deep-trivial-symplectic-root-words-commute
requires: []
---

The plan is that of `deep-trivial-root-words-commute-boundedly-proof`. It is written out in full.

**Convention.** For words `u, v` in the letters `X_alpha(t)`, `t in qR`, write `u ~ v` if `u v^(-1)` is a product of boundedly many conjugates of Chevalley relators over `qR` and their inverses. *Bounded* means bounded by a number that depends only on `g` and `L`. The relation may be used boundedly many times in a row and inside bounded words. `X_alpha(0) ~ 1`, `X_alpha(t)^(-1) ~ X_alpha(-t)`, and the commutator relation for `(beta, alpha)` follows from the one for `(alpha, beta)`.

**Weights.** Roots are written as `2 eps` (long) and `eps + eta` (short), where `eps, eta` are signed weights `+-eps_i` with different indices.

**(E1)** A short root `alpha = eps + eta` is `gamma + delta` with `gamma = eps - zeta`, `delta = zeta + eta`, where `zeta` is a weight with a third index. No other positive combination of `gamma, delta` is a root, and `[x_gamma(s), x_delta(t)] = x_alpha(+-st)`.

**(E2)** Let `alpha = 2 eps` be long and `eta` a weight with another index. Put `gamma = eps - eta`, `delta = 2 eta`, `kappa = gamma + delta = eps + eta`. Then `alpha = 2 gamma + delta`, and `[x_gamma(s), x_delta(t)] = x_kappa(+-st) x_alpha(+-s^2 t)`. Indeed `x_gamma(s)` sends the vector `v_eta` to `v_eta +- s v_eps`, and `(v_eta +- s v_eps)^((x)2) = v_eta (x) v_eta +- s(v_eta (x) v_eps + v_eps (x) v_eta) + s^2 v_eps (x) v_eps`. The roots `kappa` and `alpha` commute.

In both cases `gamma, delta, kappa` are different from `alpha` and `-alpha`.

## 1. Splitting the modulus

Write `M = M_1 M_2`, where every prime factor of `M_1` divides `q` and `gcd(M_2,q) = 1`. Then `R = R_1 x R_2` with `R_i = Z/M_i`. Let `e = (0,1)`. As `q` is a unit in `R_2`, `eR = 0 x R_2` is contained in `q^k R` for all `k`, and `q^k R = q^k R_1 x R_2`.

**(1.1)** If `a in (1-e)qR` and `b in eR`, then `[X_alpha(a), X_beta(b)] ~ 1` for all roots `alpha, beta`.

If `beta != -alpha`, all parameters on the right side of the relation contain the factor `ab = 0`; for `beta = alpha` use additivity. Let `beta = -alpha`. If `beta` is short, (E1) for `beta` gives `X_beta(b) ~ [X_gamma(+-b), X_delta(e)]`. If `beta` is long, (E2) for `beta` with `s = e` gives `X_beta(b) ~ X_kappa(+-b)[X_gamma(e), X_delta(+-b)]` with suitable signs, because `e^2 = e` and `eb = b`. All roots on the right are different from `+-alpha`, and all parameters lie in `eR`. So `X_alpha(a)` commutes with each letter, up to `~`.

Split every letter of `w` and every `t` as `(1-e)t + et` and sort by (1.1): `w ~ w_1 w_2`, with letters of `w_1` over `q^K R_1 x 0` and letters of `w_2` over `0 x R_2`, both of length at most `L`. The matrix values of `w_1` and `w_2` lie in different factors of `Sp_2g(R_1) x Sp_2g(R_2)`, so both are 1. By (1.1) it is enough to show `[w_1, X_gamma(t)] ~ 1` for `t in q^3 R_1` and `[w_2, X_gamma(t)] ~ 1` for `t in R_2`.

## 2. The part prime to q

We may assume `M_2 >= 2`, since otherwise all these parameters are 0. Relations with parameters in `0 x R_2` are the Chevalley relations of the ring with identity `Z/M_2`. If there were no bound for some `L`, then for every `v` there would be a modulus `m_v`, a word `w_v` of length at most `L` over `Z/m_v` with matrix value 1, and a root element, whose commutator needs more than `v` relators. Let `A` be a nonprincipal ultraproduct of the rings `Z/m_v`. On a large set the lengths, signs and roots are constant, so we get a word over `A` with matrix value 1 and a root element over `A`. By Lavrenov, *Another presentation for symplectic Steinberg groups*, J. Pure Appl. Algebra 219 (2015), 3755--3780, the kernel of the map from the Steinberg group of type `C_g` over `A` to `Sp_2g(A)` is central for every commutative ring `A` and `g >= 3` (Main Theorem in the arXiv version, https://arxiv.org/abs/1405.4296; his generators are `X_alpha(+-t)`, so the presentations agree). So the commutator is a product of some finite number `b` of conjugates of relators over `A`. The finitely many identities in `A` that are used hold on a large set of indices, so there `b` relators are enough, a contradiction for `v > b`. (Thom, arXiv:2612.24298, Lemma 4.1, has the same argument and the same citation. Nothing here depends on that preprint.)

## 3. The part where q is nilpotent

From now on all parameters are in `R_1`, that is, in the ideal `(1-e)R`; `q^k` as a parameter stands for `(1-e)q^k`. In `R_1` the element `q` is nilpotent. Put `J = q^3 R_1`. For `a, b in qR_1` the element `1 + ab` is a unit of `R_1`, and so is `q - 1`.

**3.1. Normal forms.** Let `Psi` be a set of roots that is contained in some positive system and contains every root of the form `i delta + j delta'` with `i, j >= 1` and `delta, delta' in Psi`. A bounded product of letters `X_delta(t)`, `delta in Psi`, `t` in an ideal `I` contained in `qR_1`, is `~` a product with exactly one letter for each `delta in Psi`, in any order fixed in advance, with parameters in `I`. This is the collection process in a nilpotent group; it is the same computation for indeterminate parameters, so the number of steps is bounded. The parameters are determined by the matrix value, because the product map from the parameters to the matrices is injective over every commutative ring. In particular, if the matrix value is 1, all parameters are 0.

**3.2. Torus elements.** For each root `alpha` there are a sign `s_alpha` and a homomorphism `phi_alpha : SL_2 -> Sp_2g` which sends the upper and lower elementary matrices with entries `a` and `b` to `x_alpha(a)` and `x_(-alpha)(s_alpha b)`. For `a, b in qR_1` and `u = 1 + ab` put

`h_alpha(a,b) = X_(-alpha)(-s_alpha b/u) X_alpha(a) X_(-alpha)(s_alpha b) X_alpha(-a/u)`.

Its matrix value is `phi_alpha(diag(u, 1/u))`. This is a diagonal matrix in the symplectic basis, and conjugation with it multiplies the parameter of `x_gamma` by a power `u^(n(gamma,alpha))`, where `n(gamma,alpha)` is an integer that is additive in `gamma`. By definition

**(3.1)** `X_alpha(a) X_(-alpha)(s_alpha b) ~ X_(-alpha)(s_alpha b/u) h_alpha(a,b) X_alpha(a/u)`.

**(3.2)** Let `h = h_alpha(a,b)`. Then `h X_gamma(t) h^(-1) ~ X_gamma(u^(n(gamma,alpha)) t)` if `gamma != +-alpha` and `t in qR_1`, and also if `gamma = +-alpha` and `t in J`.

*First case.* Let `Psi` be the set of roots `i alpha + j gamma` with `j >= 1`, `i` any integer. It satisfies the condition in 3.1: a linear functional with value 0 on `alpha` and 1 on `gamma` is positive on `Psi`, and a small perturbation of it is nonzero on all roots and still positive on `Psi`. It does not contain `+-alpha`, and no root in it is opposite to `alpha` or `-alpha`. By the relations, conjugation with a letter `X_(+-alpha)(c)`, `c in qR_1`, sends a letter `X_delta(t)`, `delta in Psi`, to a bounded product of letters with roots in `Psi` and parameters in the ideal generated by `t`. So conjugation with `h`, which has four letters, sends `X_gamma(t)` to a bounded product of such letters, and by 3.1 this is `~` the normal form given by its matrix value `x_gamma(u^(n(gamma,alpha)) t)`.

*Second case.* If `gamma` is short, write `t = +-qs` with `s in qR_1` and use (E1): `X_gamma(t) ~ [X_(gamma')(q), X_(delta')(s)]`, with roots different from `+-alpha`. If `gamma` is long, write `t = +-q^2 s` with `s in qR_1` and use (E2): `X_gamma(t) ~ X_kappa(+-qs)[X_(gamma')(q), X_(delta')(s)]` with suitable signs. By the first case, conjugation with `h` multiplies the parameters by the powers of `u` that belong to the roots. As `n(.,alpha)` is additive, the same relation, read backwards with the new parameters, gives `X_gamma(u^(n(gamma,alpha)) t)`.

As the scalars are units, (3.2) also describes conjugation with `h^(-1)`, and, for `t in J`, with bounded products of elements `h_alpha(a,b)` for any `alpha`.

**3.3. Gauss decomposition.** Let the simple roots be `alpha_i = eps_i - eps_(i+1)` for `i < g` and `alpha_g = 2 eps_g`. Write `beta > 0` for positive roots.

**(3.3)** Every word of bounded length in the letters `X_(-alpha_i)(t)` and `X_beta(t)`, `beta > 0`, with all `t in J`, is `~ n^- h n^+`, where `n^-` is a bounded product of letters `X_(-beta)(t)`, `beta > 0`, `t in J`, `h` is a bounded product of elements `h_(alpha_i)(a,b)` with `a, b in J`, and `n^+` is a normal form as in 3.1 for the positive roots, with parameters in `J`.

Induction on the length; the empty word is clear. Let the word be `n^- h n^+` followed by one more letter. If the letter is `X_beta(t)`, `beta > 0`, use 3.1. Let it be `X_(-alpha)(t)` with `alpha = alpha_i`. Write `n^+ ~ v X_alpha(a)`, where `v` is a product of letters `X_beta`, `beta > 0`, `beta != alpha`. With `b = s_alpha t`, `u = 1 + ab`, `t' = t/u`, `a' = a/u`, (3.1) gives `n^+ X_(-alpha)(t) ~ v X_(-alpha)(t') h_alpha(a,b) X_alpha(a')`.

- `v X_(-alpha)(t') ~ X_(-alpha)(t') v'`, where `v'` is a bounded product of letters `X_beta`, `beta > 0`, `beta != alpha`, with parameters in `J`. For the new letters have roots `i beta - j alpha` with `i, j >= 1`; since `beta` is positive and not `alpha`, some other simple root has a positive coefficient in it, so this root is positive and not `alpha`.
- `v' h_alpha(a,b) ~ h_alpha(a,b) v''` with `v''` of the same kind, by the first case of (3.2).
- `h X_(-alpha)(t') ~ X_(-alpha)(t'') h` with `t'' in J`, by (3.2) for elements of `J`.

So the new word is `~ (n^- X_(-alpha)(t''))(h h_alpha(a,b))(v'' X_alpha(a'))`, and the last factor is brought to normal form.

**3.4. Deep letters.** For every `beta > 0` there is a number `K_beta >= 3`, depending only on `g` and `beta`, such that `X_(-beta)(t)` with `t in q^(K_beta) R_1` is `~` a bounded product of letters `X_(-alpha_i)(s)`, `s in J`. Let `K(g)` be the largest `K_beta`.

- `beta = alpha_i`: `K_beta = 3`.
- `beta = eps_i - eps_j` with `j >= i + 2`: by (E1), `X_(-beta)(+-q^3 t) ~ [X_(-alpha_i)(q^3), X_(-beta')(t)]` with `beta' = eps_(i+1) - eps_j`. So `K_beta = K_(beta') + 3`.
- `lambda = 2 eps_i` and `kappa = eps_i + eps_(i+1)`, for `i = g-1, g-2, ..., 1`. Let `delta = 2 eps_(i+1)`, for which `K_delta` is known; the start is `i = g-1`, where `delta = alpha_g` and `K_delta = 3`. By (E2) there are signs `s_1, s_2` with `[X_(-alpha_i)(s), X_(-delta)(t)] ~ X_(-kappa)(s_1 st) X_(-lambda)(s_2 s^2 t)`. Let `t in q^(K_delta) R_1`. Use this for the pairs `(q^4, t)` and `(q^3, qt)`. The parameters of `X_(-kappa)` agree, and `X_(-kappa)`, `X_(-lambda)` commute. So the first commutator times the inverse of the second is `~ X_(-lambda)(s_2(q^8 - q^7)t) = X_(-lambda)(s_2 q^7 (q-1) t)`. As `q - 1` is a unit in `R_1`, this gives `K_lambda = K_delta + 7`. Then for `t in q^(K_lambda) R_1`, `X_(-kappa)(s_1 q^3 t) ~ [X_(-alpha_i)(q^3), X_(-delta)(t)] X_(-lambda)(-s_2 q^6 t)`, so `K_kappa = K_lambda + 3`.
- `beta = eps_i + eps_j` with `j >= i + 2`: by (E1), `X_(-beta)(+-q^3 t) ~ [X_(-alpha_i)(q^3), X_(-beta')(t)]` with `beta' = eps_(i+1) + eps_j`. So `K_beta = K_(beta') + 3`, by induction on `j - i`.

**3.5. End of the proof.** By 3.4 and (3.3), `w_1 ~ n^- h n^+`. Order the symplectic basis as `v_1, ..., v_g, v_g*, ..., v_1*`, where `v_i` has weight `eps_i` and `v_i*` weight `-eps_i`. Then positive root elements are upper unitriangular, negative ones lower unitriangular, and the `h_alpha(a,b)` have diagonal matrix values. The matrix value of `n^- h n^+` is 1, so the lower triangular matrix of `n^- h` is the inverse of the upper unitriangular matrix of `n^+`. Hence `n^+`, `h` and `n^-` all have matrix value 1. By 3.1, `n^+ ~ 1` and `n^- ~ 1`, so `w_1 ~ h`. By (3.2), for `t in J`, `h X_gamma(t) h^(-1) ~ X_gamma(ct)`, where `c` is the factor by which conjugation with the matrix value of `h` multiplies the parameter of `x_gamma`. This matrix value is 1. If `chi(eps)` is its diagonal entry at the weight `eps`, then `c = chi(eps) chi(eta)` for `gamma = eps + eta` and `c = chi(eps)^2` for `gamma = 2 eps`. So `c = 1`. Therefore `[w_1, X_gamma(t)] ~ 1` for all `gamma` and all `t in q^3 R_1`. QED
