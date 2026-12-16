---
rg: 2
id: flat-contracting-groups-have-equal-exponents-proof
kind: route
title: "Affine maps that intertwine an element with its sections turn paths into chains of points; on each orbit of a nilpotent group the sections of a long element have almost the same length"
target: flat-contracting-groups-have-equal-exponents
requires: []
---

We write N26 for Nekrashevych, [arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1), and N31 for Nekrashevych, [arXiv:2610.31530v1](https://arxiv.org/abs/2610.31530v1).

**Notation.** `G` is an infinite, finitely generated contracting group with alphabet `X`, `D = |X|`, and nucleus `N`. `g(xw) = g(x) g|x(w)`, so `g|xw = (g|x)|w` and `(gh)|v = g|h(v) . h|v`. `l` is the word length for a finite symmetric generating set `S` that contains `N`. Then

    eta_p  =  lim over n of  ( limsup for l(g) -> infinity of  (sum over v in X^n of l(g|v)^p)^(1/p) / l(g) )^(1/n) ,

with the maximum over `v` for `p = infinity`. The limit exists and does not depend on `S` (N26, Proposition 5.1).

A *path* at level `n` is a sequence `v_0, v_1, ..., v_m` in `X^n` with `v_i = s_i(v_(i-1))`, `s_i in S`. Put `g_i = s_i ... s_1`. For a finite set `N'` that contains `N` the path is `N'`-*essential* if `g_m|v_0` is not in `N'`. A function `f >= 0` on `S x X^n` is `N'`-*admissible* if the sum of the `f(s_i, v_(i-1))` is at least 1 for every `N'`-essential path. `M_p(n)` is the infimum of the sums of all `f(s,v)^p`, and `theta_p = lim M_p(n)^(1/(np))`. This does not depend on the choice of `N'` and `S` (N26, Proposition 4.4 and the propositions around it). We use from N26:

    (0.1)   eta_p <= theta_p   for 1 <= p <= infinity         ((4) in the introduction; Proposition 5.2, whose proof also works for p = 1)
    (0.2)   theta_p <= D^(1/p) theta_infinity                 ((3) in the introduction; Proposition 4.9)
    (0.3)   eta_infinity = theta_infinity < 1                 (Proposition 7.5; `< 1` since `G` is contracting)

## 1. Virtually abelian groups: the affine maps

Let `G` be virtually abelian. It has a normal subgroup `T` of finite index that is isomorphic to `Z^d`, `d >= 1`. `G` acts on `R^d` by isometries, properly and with compact quotient, such that `T` acts by translations. (The obstruction to an affine action that extends the translations is in `H^2(G/T; R^d) = 0`, and there is an inner product that is invariant under the finite group of linear parts.) We write `g y` for this action and `T` also for the lattice in `R^d`.

**(1.1)** *There are affine maps `beta_x : R^d -> R^d`, for `x in X`, with `g|x . beta_x = beta_(g(x)) . g` for all `g in G`.*

*Proof.* Choose a letter `x` in each orbit of `G` on `X`. Let `H` be its stabilizer. `phi(h) = h|x` is a homomorphism `H -> G`. Let `L` be the group of all `t in T` that are in `H` with `phi(t) in T`. It has finite index in `H` and is normal in `H`. Let `A` be the linear map with `A t = phi(t)` for `t in L`. Put

    beta_x(y)  =  average over the cosets Lh in H of  phi(h)^(-1) ( A(h y) ) .

This does not depend on the choice of `h`, because `phi(th)^(-1) A(th y) = phi(h)^(-1) (A(hy) + A t - phi(t))`. Every term is affine in `y` with linear part `phi(h)_0^(-1) A h_0`, where the index 0 means the linear part. This is `A`, because `phi(h t h^(-1)) = phi(h) phi(t) phi(h)^(-1)` for `t in L`. So `beta_x` is affine with linear part `A`. For `h' in H` replace `h` by `h h'`: `beta_x(h' y) = phi(h') beta_x(y)`. For another letter `r(x)` in the orbit put `beta_(r(x)) = r|x . beta_x . r^(-1)`. If `r` is replaced by `r h` with `h in H`, this does not change. And for `g in G` we get `beta_(g(r(x))) = (gr)|x . beta_x . r^(-1) g^(-1) = g|r(x) . beta_(r(x)) . g^(-1)`. QED

For `v = x_1 ... x_n` put `beta_v = beta_(x_n) ... beta_(x_1)`, and let `A_v = A_(x_n) ... A_(x_1)` be its linear part. By induction on `n`

    (1.2)   g|v . beta_v  =  beta_(g(v)) . g .

Fix a point `o in R^d`. By the lemma of Svarc and Milnor there is `C >= 1` with

    (1.3)   |go - o| <= C l(g) ,      l(g) <= C |go - o| + C      for all g in G.

**(1.4)** *There is `k` with `||A_v|| <= 1/2` for all `v in X^k`. So `R = sup over all words v of |beta_v(o) - o|` is finite.*

*Proof.* By (1.2) `g|v(beta_v(o)) - beta_(g(v))(o) = A_(g(v))(go - o)`. So for fixed `k` there is `C_k` with `|A_(g(v))(go - o)| <= C l(g|v) + C_k` for `v in X^k`. Let `eta_infinity < q < 1`. If `k` is large, then `l(g|v) <= q^k l(g)` for all `v in X^k` and all `g` with `l(g)` large enough. Let `t in T`, `w in X^k`, `g = t^m` and `v = g^(-1)(w)`. Then `m |A_w t| <= C q^k (C m |t| + C) + C_k`. Divide by `m` and let `m` go to infinity: `|A_w t| <= C^2 q^k |t|`. `T` spans `R^d`, and the vectors `t/|t|` are dense in the unit sphere. So `||A_w|| <= C^2 q^k`, which is at most `1/2` if `k` is large. The words of length `k` give finitely many contractions with factor 1/2, so the points `beta_v(o)` stay in a bounded set for all words whose length is a multiple of `k`, and so for all words. QED

Put `S_p(n) = max over unit vectors u of (sum over v in X^n of |A_v u|^p)`.

## 2. The upper bound for theta_p

This section is a special case of N31, Proposition 6.6. We write it out, because it is short.

For `s in S` let `u_s = s^(-1) o - o`, and `f(s, v) = |A_v u_s|`. Consider a path as above, and the points

    q_i  =  beta_(v_0)( g_i^(-1) o ) ,       i = 0, ..., m .

By (1.2) for `g_(i-1)` at `v_0`: `beta_(v_0) g_(i-1)^(-1) = (g_(i-1)|v_0)^(-1) beta_(v_(i-1))`. Since `g_i^(-1) = g_(i-1)^(-1) s_i^(-1)` and `g_(i-1)|v_0` acts by an isometry,

    |q_i - q_(i-1)|  =  | beta_(v_(i-1))(s_i^(-1) o) - beta_(v_(i-1))(o) |  =  f(s_i, v_(i-1)) .

On the other hand `q_m = h^(-1) beta_(v_m)(o)` with `h = g_m|v_0`, so

    |q_m - q_0|  >=  |h^(-1) o - o| - 2R .

Let `N'` be the union of `N` and the set of all `h` with `|h^(-1) o - o| <= 2R + 1`. It is finite, since the action is proper, and does not depend on `n`. If the path is `N'`-essential, then the sum of the `f(s_i, v_(i-1))` is at least `|q_m - q_0| >= 1`. So `f` is `N'`-admissible, and

    M_p(n)  <=  sum over s in S, v in X^n of |A_v u_s|^p  <=  |S| max|u_s|^p S_p(n) .

So `theta_p <= liminf S_p(n)^(1/(np))` for `1 <= p < infinity`.

## 3. The lower bound for eta_p

Fix `n` and `p`, and let `u` be a unit vector with `sum of |A_v u|^p = S_p(n)`. Since the quotient of `R^d` is compact, there are `g_m in G` with `|g_m o - o - m u|` bounded. By (1.3) `l(g_m) <= C m + C'`. By (1.2), as in the proof of (1.4),

    |A_(g(v))(go - o)|  <=  |g|v o - o| + 2R  <=  C l(g|v) + 2R .

`g = g_m` permutes `X^n`. So the `l^p` norm of the numbers `l(g_m|v)`, `v in X^n`, is at least `C^(-1) m S_p(n)^(1/p) - C''`, where `C''` depends on `n` but not on `m`. Divide by `l(g_m)` and let `m` go to infinity: the limsup in the definition of `eta_p` is at least `C^(-2) S_p(n)^(1/p)`. So `eta_p >= limsup S_p(n)^(1/(np))`.

Together with Section 2 and (0.1): `theta_p <= liminf S_p(n)^(1/(np)) <= limsup S_p(n)^(1/(np)) <= eta_p <= theta_p`. So all are equal. Finally, if `e_1, ..., e_d` is an orthonormal basis, then `||A_v||^p <= d^p max |A_v e_j|^p`, so `S_p(n) <= sum over v of ||A_v||^p <= d^(p+1) S_p(n)`. This gives the formula in item 1. For `p = infinity` equality is (0.3).

*The dimensions.* `l.dim` is the infimum over all `p > 0` with `eta_p < 1`. For `p >= 1` the two sequences agree, so it is enough to show that `eta_1 >= 1`, or that both dimensions are 0. The subgroups `T_n = {t in T : A_v t = 0 for all v in X^n}` increase with `n`, since `A_(vw) = A_w A_v`. So they are constant from some `n_0` on.

- *`T_n = T` for `n = n_0`.* Then all `A_v` with `v in X^n` are 0, and `|g|v o - o| <= 2R` for all `g`. So these sections stay in a finite set, and `eta_p = 0` for all `p`. `theta_infinity = eta_infinity = 0`, so `u.dim = 0`, and `l.dim <= c.dim <= u.dim`.
- *There is `t in T` that is in no `T_n`.* Let `n` be given and `v in X^n` with `A_v t != 0`. Let `j` be the length of the orbit of `v` under `t`, and `h = t^j|v`. By (1.2) `h^m` moves `beta_v(o)` by `m j A_v t`. For some `m` with `1 <= m <= |G/T|` the element `h^m` is in `T`, so `m j A_v t` is a nonzero vector of the lattice `T`. So `j |A_v t| >= c`, where `c > 0` depends only on `G`. By (1.2) the linear part of `t|v` takes `A_v` to `A_(t(v))`, and it is an isometry. So `|A_w t| = |A_v t|` for all `j` words `w` in the orbit, and `S_1(n) |t| >= c`. This holds for all `n`, so `eta_1 >= 1`, and `eta_p >= eta_1 >= 1` for `p < 1`. QED

*Example 1.* `g = 1` in `Z` acts on the letters `0, 1` as the odometer with base 2 and on `0', 1', 2'` as the odometer with base 3: `m|x = (m + x - y)/2` with `y = m(x)`, and `m|x' = (m + x' - y')/3`. So the linear parts are 1/2 and 1/3, and they commute. `S_p(n) = (2/2^p + 3/3^p)^n`. For `eta_infinity` let `p` go to infinity in `eta_infinity <= eta_p <= D^(1/p) eta_infinity`: `eta_infinity = 1/2`. By N26, Proposition 7.3, `u.dim = log 5/log 2`.

*Example 2.* Choose the letters as the cosets `rH`, `H = 2Z x 3Z`, with one representative `r` for each, and `r|x = 1` for the base letter `x`. Then `beta_(r(x)) = beta_x . r^(-1)` has the linear part `A = diag(1/2, 1/3)` for the six cosets of translations, and `A` times the exchange for the six others. For `|(a,b)|_p^p = |a|^p + |b|^p` one has `sum over x of |A_x u|_p^p = 6 (2^(-p) + 3^(-p)) |u|_p^p`. So the sum over `X^n` is the `n`-th power. As in Example 1, `eta_infinity = 1/2`. The action is contracting, because `l(g|x) <= l(g)/2 + const` for the length that belongs to `|a| + |b|`. `G` is transitive on `X`. The sections of the stabilizer `H` at the base letter are all of `Z^2`. So on the 12 words of length 2 that begin with this letter there are as many orbits as `Z^2` has on `G/H`, and these are two. (A program confirmed the numbers of orbits and the values of `eta_p` on the first three levels.)

## 4. Nilpotent groups

**(4.1)** *Let `P` be a finitely generated nilpotent group with word length `l`, and `r in P`. Then for every `e > 0` there is `C_e` with `l(r^(-1) g r g^(-1)) <= e l(g) + C_e` for all `g in P`.*

*Proof.* The torsion subgroup of `P` is finite, and dividing by it changes lengths by a bounded amount. So we may divide by it. Then `P` is a lattice in a simply connected nilpotent Lie group with Lie algebra `V`. Let `V = V^1 > V^2 > ... > V^(q+1) = 0` be the lower central series, and choose `V_i` with `V^i = V_i + V^(i+1)`, a direct sum. For `g = exp(sum of x_i)` with `x_i in V_i` the length `l(g)` lies between two constant multiples of `max |x_i|^(1/i)`, up to an additive constant (Guivarc'h; Bass). Let `r = exp(y)`. Then `g r g^(-1) = exp(z)` with `z = sum over j of (ad x)^j y / j!`. This is a sum of brackets of `x_(i_1), ..., x_(i_j), y_a`, each contained in `V^(i_1 + ... + i_j + a)` and bounded by a constant times `(1 + l(g))^(i_1 + ... + i_j)`. Such a bracket has a component in `V_i` only for `i >= i_1 + ... + i_j + a`, and `a >= 1`. So the component of `z` in `V_i` is at most a constant times `(1 + l(g))^(i-1)`, and `l(g r g^(-1))` is at most a constant times `(1 + l(g))^((q-1)/q)` plus a constant. QED

*Proof of item 2.* Let `P` be a nilpotent subgroup of finite index `m`. The word lengths of `P` and `G` on `P` are equivalent. Since `G` is transitive on `X^n`, every orbit of `P` on `X^n` has at least `D^n/m` elements: for a word `v` with stabilizers `G_v` and `P_v` we have `m [P : P_v] = [G : P_v] >= [G : G_v] = D^n`. Fix `n` and `e > 0`. In each orbit of `P` on `X^n` fix a word `v_0`, and for every `v` in this orbit choose `r_v in P` with `r_v(v_0) = v`. In what follows `C` stands for constants that depend on `n`, `e` and the `r_v`, but not on `g in P`. We have

    (r_v^(-1) g r_v)|v_0  =  r_v^(-1)|g(v) . g|v . r_v|v_0 ,

so `l(g|v)` and `l((r_v^(-1) g r_v)|v_0)` differ by at most `C`. Write `r_v^(-1) g r_v = c g` with `c` as in (4.1). Then `(c g)|v_0 = c|g(v_0) . g|v_0`, and `l(c|w) <= K_n l(c)` for all `w in X^n`, where `K_n >= 1` is at least the length of every section of a generator at a word of length `n`. By (4.1), with `e/K_n` in place of `e`,

    | l(g|v) - l(g|v_0) |  <=  e l(g) + C     for all g in P and all v in the orbit of v_0.

Use this for the orbit that contains a word `v` with the largest `l(g|v)`. So the `l^p` norm of the numbers `l(g|v)`, `v in X^n`, is at least `(D^n/m)^(1/p) (max over v of l(g|v) - 2 e l(g) - 2C)`. Divide by `l(g)`, take the limsup over `g in P`, and let `e` go to 0. The limsup over `g in P` of `max l(g|v)/l(g)` is the same as over all `g in G`: write `g = h f` with `h in P` and `f` in a finite set; then `g|v = h|f(v) . f|v`. Now take the `n`-th root and let `n` go to infinity. The factor `m^(-1/(np))` tends to 1, so `eta_p >= D^(1/p) eta_infinity`. By (0.1), (0.2) and (0.3) `eta_p <= theta_p <= D^(1/p) theta_infinity = D^(1/p) eta_infinity`. So all are equal.

*The dimensions.* Since `D >= 2` and `G` is transitive on all levels, the orbits of `G` on the infinite words are infinite, so they grow at least linearly. By a result quoted in N26 before Corollary 7.6 (Nekrashevych, *Self-similar groups*, Proposition 2.13.8) `log D/(-log theta_infinity) + e'` is for every `e' > 0` an upper bound for the degree of this growth. So `log D >= -log eta_infinity`, that is, `D eta_infinity >= 1`. So `eta_p >= eta_1 >= 1` for `p <= 1`, and the infimum of the `p` with `eta_p < 1` is `log D/(-log eta_infinity)`. This is `u.dim` (N26, Proposition 7.3), and `l.dim <= c.dim <= u.dim`. QED

## 5. Items 3 and 4 and the table

*Proof of item 3.* Let `G` be faithful with `c.dim <= 1`. If `l.dim < 1`, then the growth of `G` is at most `exp(C n^a)` for every `a` with `l.dim < a < 1` (N26, Corollary 5.5), and so at most `exp(n^a')` for all large `n`, for every `a' < 1` that is larger than `a`. This is excluded. So `1 <= l.dim <= c.dim <= 1`. If `eta_1 < 1`, then `eta_p <= D^(1/p - 1) eta_1 < 1` for some `p < 1` (N26, Proposition 5.1), so `l.dim < 1`, which is not the case. So `1 <= eta_1 <= theta_1`. For `q > 1` we have `theta_q < 1`, since `theta` does not increase, and `theta_1 <= D^(1 - 1/q) theta_q < D^(1 - 1/q)` by (3) in the introduction of N26. Let `q` tend to 1: `theta_1 <= 1`. For contracting groups generated by automata of polynomial activity `c.dim <= 1` is Theorem 6.1 of [arXiv:2305.14545v4](https://arxiv.org/abs/2305.14545v4). QED

*Proof of item 4.* Let `eta_infinity > 0`. By N26, Proposition 5.1, `eta_p <= D^(1/p) eta_infinity` for all `p > 0`.

Let `G` have common leaders, and `p > 0`, `e > 0`. For the elements `g` in the definition the sum of `l(g|v)^p` over the words of length `n` is at least `exp(-e n) D^n (exp(-e n) eta_infinity^n l(g))^p`. So `eta_p >= exp(-e/p - e) D^(1/p) eta_infinity`. Let `e` go to 0.

Now let `eta_p = D^(1/p) eta_infinity` for one finite `p > 0`. Let `e > 0` be given and `d > 0` small. If `n` is large, then there are arbitrarily long `g` such that the mean of `l(g|v)^p` over the `D^n` words is at least `m^p`, where `m = exp(-d n) eta_infinity^n l(g)`, and such that `l(g|v) <= M = exp(d n) eta_infinity^n l(g)` for all `v`. Let `s` be the share of the words with `l(g|v)^p >= m^p/2`. Then `m^p <= s M^p + m^p/2`, so `s >= (m/M)^p/2 = exp(-2dpn)/2`. If `d` is small and `n` is large, then `s >= exp(-e n)`, and `m/2^(1/p) >= exp(-e n) eta_infinity^n l(g)`. So `G` has common leaders.

The last sentence follows from (0.1), (0.2) and (0.3): `D^(1/p) eta_infinity = eta_p <= theta_p <= D^(1/p) eta_infinity` for `p >= 1`. So `l.dim = c.dim = u.dim`, by N26, Proposition 7.3. If `l.dim = u.dim`, then `eta_p = D^(1/p) eta_infinity` for all `p > l.dim`, by N26, Proposition 7.7, so for one finite `p`. QED

*The group `G_w`.* The automaton with the states `a, b, c, d, 1` is bounded, so the group is contracting (arXiv:2305.14545v4, after Corollary 6.2). In the notation of [arXiv:1909.01272v2](https://arxiv.org/abs/1909.01272v2), Section 2.1, `b_w`, `c_w`, `d_w` for `w = 0101...` belong to the sequences `PPPP...`, `PIPI...`, `IPIP...`, and these are `b = (a, b)`, `c = (a, d)`, `d = (1, c)`. This sequence has two symbols and is not eventually constant, so the growth is intermediate. All of `a, b, c, d` are involutions, and `(ab)^2 = (ba, ab)` with `ba = (ab)^(-1)`. So the section of `(ab)^(2^n)` at every word of length `n` is `ab` or its inverse, and `ab` has infinite order. Let `g = (ab)^(2^n m)`. All its sections at words of length `n` have the same length `L = l((ab)^m)`, and `l(g) <= 2^n L`. So `eta_p >= 2^(1/p - 1)`. In the other direction `b, c, d` and 1 form a group, so a shortest word for `g` alternates between `a` and the others. The sections of `a` are 1, those of the others have length at most 1. So `l(g|x) <= (l(g) + 1)/2` and `eta_infinity <= 1/2`. By (0.2) and (0.3) `theta_p <= 2^(1/p) eta_infinity <= 2^(1/p - 1)`. So `eta_p = theta_p = 2^(1/p - 1)` for all `p >= 1`, and `l.dim = c.dim = 1`. Also `eta_infinity >= 2^(-1/p) eta_p >= 1/2`, so `eta_infinity = 1/2` and `u.dim = 1`.

*The group `G x Z`.* Let `G` be the group of `multispinal-groups-need-not-be-amenable`, with 60 letters. It is generated by the finite group `Q` and by `m(Q)`. The sections of `q in Q` at letters are 1, those of `m(q)` are `m(q)`, `q` or 1. An element of length `l` is a product of at most `l` factors that are alternately in `Q` and in `m(Q)`, so its sections at letters have length at most `(l + 1)/2`. So `eta_infinity(G) <= 1/2`. For the binary odometer on `Z` it is 1/2, and `eta_infinity` of the product is the larger of the two, so 1/2. The element `(1, 2^n m)` has the section `(1, m)` at each of the `120^n` words of length `n`. So `eta_p >= 120^(1/p)/2`, and by (0.2) and (0.3) `theta_p <= 120^(1/p)/2`. So `eta_p = theta_p = 120^(1/p)/2` for all `p >= 1`, and all three dimensions are `log 120/log 2`. (For the dimensions this is N26, Proposition 7.13.) The product is not amenable, since it contains `G`.

*Grigorchuk's group.* `l.dim = 0.767...` is Example 5.6 in N26. `theta_1 = 1` is in the introduction there. So `c.dim >= 1`, and `c.dim <= 1` by the theorem on automata of polynomial activity.
