---
rg: 2
id: small-left-right-models-force-hyperlinearity-proof
kind: route
title: Average the state of the model over a random walk of the right moves; its entropy is at most log n, so after about log n steps it is nearly invariant, and the commutation error is still small
target: small-left-right-models-force-hyperlinearity
requires:
  - central-extension-commuting-permutation-test
  - gaussian-left-right-action-finite-iff-ce
---

`F` is free on `a_1,...,a_k`. For a word `w` in `F` write `a_w`, `b_w` for the corresponding products of permutations. Permutations act on functions on `V` by `(g xi)(v) = xi(g^(-1)v)`. Logarithms are natural, and `L = log(n+2) > 1`.

**Lemma.** Let `V` have `n` points, let `xi` be a function from `V` to the unit vectors of a Hilbert space `K`, let `delta`, `eta` be as in Theorem 3, and let `t(w) = n^(-1) <b_w xi, xi>`. Let `0 < theta <= 1`, `m = 2k+1` and `J = ceil(L/theta)`. There is a density matrix `rho` on `C^V` with

1. `||b_s rho b_s^* - rho||_1 <= 2 (2 m theta)^(1/2)` for every generator `s`;
2. `|tr(rho b_w) - t(w)| <= 2J eta + 2J(|w| + J) delta` for every word `w`.

*Proof.* Choose an orthonormal basis of `K` and regard `xi` as the matrix with rows `xi(v)`. Put `rho_0 = n^(-1) xi xi^*`, with entries `n^(-1) <xi(v), xi(v')>`. This is a density matrix, and `tr(rho_0 b_w) = t(w)`. Let `S` consist of 1, the `a_i` and their inverses, and `rho_(j+1) = m^(-1) sum_(s in S) b_s rho_j b_s^*`. The von Neumann entropy `H` satisfies

`H(rho_(j+1)) - H(rho_j) = m^(-1) sum_s D(b_s rho_j b_s^* || rho_(j+1)) >= (2m)^(-1) sum_s ||b_s rho_j b_s^* - rho_(j+1)||_1^2`,

because all `b_s rho_j b_s^*` have the entropy of `rho_j`, and by Pinsker's inequality. Entropies are between 0 and `log n`. So for some `j < J` the left side is at most `L/J <= theta`, and every norm on the right is at most `(2m theta)^(1/2)`. Compare with the term `s = 1`. This gives 1 for `rho = rho_j`.

For 2, `tr(rho_j b_w)` is the average of `t(s_1^(-1) ... s_j^(-1) w s_j ... s_1)` over `s_1,...,s_j` in `S`. It is enough to show

`|t(s^(-1) w s) - t(w)| <= 2 eta + 2|w| delta`

and to add this up over at most `J` steps, in which the words have length at most `|w| + 2i`, `i = 0,...,J-1`. Now `t(s^(-1)ws) = n^(-1) <b_w b_s xi, b_s xi>`. Replacing `b_s xi` twice by `a_s^(-1) xi` costs at most `2 eta`. The functions `b_w a_s^(-1) xi` and `a_s^(-1) b_w xi` have at `v` the values `xi(a_s b_w^(-1) v)` and `xi(b_w^(-1) a_s v)`. These are equal except for at most `|w| delta n` points, so replacing the first by the second costs at most `2|w| delta`. The result is `n^(-1) <a_s^(-1) b_w xi, a_s^(-1) xi> = t(w)`. ∎

**From the lemma to amenable traces.** Take a sequence of models with `delta L^2 + eta L -> 0` for which `t(w)` converges to a number `T(w)` for every `w`. Choose `theta -> 0` so slowly that the right side of 2 still tends to 0 for every `w`. On the direct sum of the spaces `C^V` let `F` act by the `b_w`. A limit of the states `x -> tr(rho x)` is a state on all bounded operators that is invariant under conjugation by `F` and has the value `T(w)` at `w`. So `T` defines an amenable trace on `C*(F)`. (If this representation is not faithful, add a faithful one and compress to the first summand, which commutes with `F`.) By Theorem 6.2.7 of Brown and Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, there is a homomorphism from `F` to the unitary group of an ultrapower `R^omega` of the hyperfinite II_1 factor, with trace `T(w)` at `w`. In particular the von Neumann algebra that `T` generates is Connes embeddable.

**Theorem 1.** In an `(r, eps)`-model with `r >= 1` let `K = l^2(B)` and `xi(v)` the basis vector at `p_v(1)`. For `v = b_i y` the third condition gives `p_y(1) = p_v(g_i^(-1))`, and it also gives `p_(a_i v)(1) = p_v(g_i^(-1))`. So `b_i xi = a_i^(-1) xi` except for at most `2 eps n` points, and in the same way `b_i^(-1) xi = a_i xi`, where both values are `p_v(g_i)`. So `eta <= 2 eps^(1/2)`, and `delta <= k^2 eps`. If `eps L^2 -> 0`, then `delta L^2 + eta L -> 0`. For a word `w` of length less than `r` let `q(w)` be its value in `Q`. Applying the third condition once for each letter gives `(b_w xi)(v) = ` the basis vector at `p_v(q(w)^(-1))`, except for at most `|w| eps n` points. By injectivity `t(w)` tends to 1 if `q(w) = 1` and to 0 otherwise. So `T` is the canonical trace of `Q`, and `L(Q)` embeds into `R^omega`. So `Q` is hyperlinear.

If `Q` is not hyperlinear, then for some `r` and `c > 0` every `(r, eps)`-model has `eps L^2 >= c^2`. This is the statement on the size.

**Theorem 2.** Let `V, a, b, h` satisfy (A), (B), (C) with `eps L^2 -> 0`. Let `omega` be a character of `Z` and `xi = omega(h)`, a function to the unit circle. By (B), `b_i xi = a_i^(-1) xi` except for `eps n` points, and with (A), `b_i^(-1) xi = a_i xi` except for `2 eps n` points. So `eta <= 3 eps^(1/2)`. Let `q(w)` be the value of `w` on the lifts. For a fixed `w` we get `b_w xi = a_w^(-1) xi` outside a proportion of points that tends to 0. If `w` is trivial in `U`, the pair `(w,1)` is a product of the generators of the fibre product used in the proof of `central-extension-commuting-permutation-test`, so `h(a_w v) = q(w) h(v)` outside such a proportion. So `T(w) = omega(q(w))` for all `w` with `q(w)` in `Z`. Let `pi` be the homomorphism from `F` to the unitary group of `R^omega` with trace `T`. It is the scalar `omega(q(w))` at these `w`. So it factors through the group generated by the lifts, and it extends to `E` by `omega` on `Z`; this is well defined, since the two agree on the elements of `Z` in that group. The direct sum of these homomorphisms over all `omega`, and of one that comes from an embedding of the hyperlinear group `U`, is injective on `E`. So `E` is hyperlinear.

**Theorem 3, item 2.** Here `T(w) = tau(phi(w)^*)`. This trace generates the opposite algebra of `M`. So this algebra is Connes embeddable, and so is `M`.

**Theorem 3, item 1.** Let `x(y)`, `y` in `L^2(M)`, be the Gaussian variables, and `f = 2^(-1/2)(x(1) - i x(i1))`. With `(gf)(x) = f(g^(-1)x)` the function `gf` is the same expression for the vector `pi(g)1`, and the integral of `(gf) conj(f)` is `<pi(g)1, 1>`. For `g = (1,w)` this is `tau(phi(w)^*)`, and `f` is fixed by all `(w,w)`. If the action is sofic, there are finite sets `V_0` with permutations `a_i`, `b_i` that commute up to a small proportion of points, and bounded functions `f_0` on `V_0`, whose joint distributions with their translates under finitely many words are close to those of `f`; first cut `f` off at a large constant. For a large number `N` let `V = V_0^N` with the diagonal permutations, and `xi_0(v_1,...,v_N) = N^(-1/2)(f_0(v_1),...,f_0(v_N))`. The permutations commute up to `N` times the old proportion. By the law of large numbers `|xi_0(v)|` is close to 1 for most `v`, and the mean of `| |xi_0|^2 - 1 |` is small. Let `xi = xi_0/|xi_0|`, with any unit vector where `xi_0 = 0`. The mean of `|xi - xi_0|^2` is small, since `(|xi_0| - 1)^2 <= | |xi_0|^2 - 1 |`. So all averages in the definition of a model change little. Choose first the cut-off, then `N`, then `V_0`. ∎
