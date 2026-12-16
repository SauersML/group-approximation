---
rg: 2
id: energy-functions-of-z2-and-bs12-proof
kind: route
title: Average over a slowly varying function for the upper bounds; use magnetic levels for Z^2 and a wave localized at two scales for BS(1,2)
target: energy-functions-of-z2-and-bs12
requires: [frobenius-stability-is-a-ground-state-trace-bound, bs12-explicit-matrix-below-the-twisted-laplacian]
---
Matrix norms are unnormalized 2-norms. `def(phi) = max_r ||phi(r) - 1||`, so `def^2 <= D`.

**1.** `e` is nondecreasing by definition. `D` and `E` are additive under direct sums and so is the dimension. If `phi_i` has dimension `k_i`, `D(phi_i) <= x_i k_i`, then sums of `n_1` copies of `phi_1` and `n_2` copies of `phi_2` give
`e(p x_1 + (1 - p) x_2) >= p E(phi_1)/k_1 + (1 - p) E(phi_2)/k_2` for all rational `p in (0,1)`. So `e` is concave on rational combinations, and as it is monotone and finite (`E(phi) <= 4 |S| k`), it is concave.
Let `<S' | R'>` be another presentation. Write `s in S` as a word in `S'` and `s' in S'` as a word in `S`. For `phi' : S' -> U(k)` let `phi(s)` be the value of `phi'` at the word of `s`. Each `r in R`, written in `S'`, is a product
of conjugates of relators in `R'`, so `D(phi) <= C D(phi')`. In the same way `||phi(word of s') - phi'(s')||^2 <= C D(phi')`. If `Psi, W` are optimal for `phi`, then
`||Psi(s') W - W phi'(s')||^2 <= C E(phi) + C D(phi')`. This gives the inequality.

**2.** If `e(x) <= C x` for `x <= x_0`, then `E(phi) <= C D(phi) <= C |R| def(phi)^2` for all `phi` with small `def(phi)`, and item 2 of the cited claim applies. For free groups every `phi` is a representation. For finite groups see the remark after Lemma A.

**Lemma A.** *Let `h >= 0` be a finitely supported function on `Gamma` with `sum h^2 = 1`. The support is the set where `h > 0`. For `x` in the support choose a word `w_x` for `x`. Suppose that for all `s in S` and all `x` such that `x` and `s^(-1) x` are in the support, the word
`s w_(s^(-1) x) w_x^(-1)` is a product of at most `N` conjugates of relators and their inverses. Then `E(phi) <= 2 k sum_s sum_x |h(s^(-1) x) - h(x)|^2 + 2 |S| N^2 def(phi)^2`.*
Proof. Let `H = l^2(Gamma) (x) C^k`, `(Psi(g) F)(x) = F(g^(-1) x)`, and `(W v)(x) = h(x) phi(w_x)^* v`. `W` is an isometry. Then
`||Psi(s) W - W phi(s)||^2 = sum_x ||h(s^(-1) x) phi(w_(s^(-1) x))^* - h(x) phi(w_x)^* phi(s)||^2`. If both `h`-values are nonzero, the matrices `phi(w_(s^(-1)x))^*` and `phi(w_x)^* phi(s)` differ by at most
`N def(phi)`. If one of them is zero, only one term is left. As a unitary matrix has norm `k^(1/2)`, the claim follows.

For a finite group take `h` constant. The first term vanishes, so `e(x) <= C x`.

**3. Upper bound for `Z^2`.** Let `S = {a, b}`, `w_x = a^i b^j` for `x = a^i b^j`, and `h(x) = g(i) g(j)`, where `g(i)` is proportional to `min(i + 1, r + 1 - i)` for `0 <= i <= r`, zero elsewhere, with `sum g^2 = 1`. Then `sum |g(i+1) - g(i)|^2 <= C/r^2`. Moving `b` past `a^i` costs `|i| <= r` relators. So
`E(phi)/k <= C (r^(-2) + r^2 x)`. Take `r` about `x^(-1/4)`.

*Lower bound.* By item 4 of the cited claim the clock and shift matrices of size `n >= 32` have `E/n >= pi/n` and `D/n = |1 - exp(2 pi i/n)|^2 <= 4 pi^2/n^2`. For small `x` take the smallest `n` with `4 pi^2/n^2 <= x`.

**4. Upper bound for `BS(1,2)`.** Write elements as pairs `(y, n)`, `y in Z[1/2]`, `n in Z`, with `a (y, n) = (y + 1, n)` and `t (y, n) = (2y, n + 1)`. Let `r >= 1`. The support is the set of `(2^(n-r) i, n)` with `0 <= n <= r` and `0 <= i < 2^r r^2`. Put
`h = g(n) (2^r r^2)^(-1/2)` there, with the same `g`. With `q = r - n` let the word be `t^(-q) a^i t^r`. Left multiplication by `t` changes `q` to `q - 1` and keeps `i`; the words agree in the free group. It changes `h` by `|g(n+1) - g(n)|` only.
Left multiplication by `a` changes `i` to `i + 2^q`. The words differ by the relation `t^q a t^(-q) = a^(2^q)`, which is a product of `2^q - 1` conjugates of the relator. For fixed `n` the number of boundary points is `2 * 2^q`, a fraction at most `2/r^2`. So Lemma A gives
`E(phi)/k <= C (r^(-2) + 4^r x)`. Take `r` with `4^r` about `x^(-1/2)`.

*Lower bound.* Let `m >= 4` and let `a, t, u, e_j, f, c_j` be as in `bs12-explicit-matrix-below-the-twisted-laplacian`, but with the angle `h = pi/4`; that is, `a e_j = c_j e_j` with `c_j = exp(i 2^j x_0)`, `x_0 = 2 pi/(2^m - 1)`, `a f = f`, and with `T = t u` and `s = 2^(-1/2)`,

    T e_j = e_(j-1) for 1 <= j <= m-1,    T e_0 = s e_(m-1) - s f,    T f = s f + s e_(m-1).

As before `D(phi) = 2 s^2 |1 - c_0|^2 = |1 - c_0|^2 <= 71 * 4^(-m)`. *We show `E(phi) >= 1/(125 m)`.* With `k = m + 1` this gives `e(71 * 4^(-m)) >= 1/(125 m (m+1))`, which is the lower bound in item 4.

Let `A, S` be the images of `a, t` in a representation, `W` an isometry, and let `G = ||A W - W a||^2 + ||S W - W T||^2`. Suppose `m G <= 1/125`, and put `eps = (m G)^(1/2)`. For a basis vector `v` let `b_v = ||(A W - W a) v||` and `d_v = ||(S W - W T) v||`. The squares of all these numbers add up to `G`.
For a subset `J` of the circle let `P_J` be the spectral projection of `A`. As `S A S^* = A^2`,

    S P_J S^* = P_(sqrt J),     sqrt J = {z : z^2 in J}.                                           (3)

For integers `j <= m - 3` let `J_j` be the arc of all `exp(i x)` with `2^(j-1) x_0 <= x < 2^(j+1) x_0`. It lies in the upper half circle, and `sqrt(J_j) = J_(j-1)` together with `-J_(j-1)`. Let `p_j = ||(1 - P_(J_j)) W e_j||` for `0 <= j <= m-3`.

*(i) The wave on the orbit has a definite scale.* For `j = m - 3` the point `c_j` has distance at least `2 sin(pi/16) >= 0.39` from the complement of `J_j`. So `p_(m-3) <= 2.6 b_(e_(m-3))`. For `1 <= j <= m-3`, `W e_(j-1) = S W e_j - (S W - W T) e_j`. By (3)
`||(1 - P_(sqrt J_j)) W e_(j-1)|| <= p_j + d_(e_j)`. The arc `-J_(j-1)` has distance at least 1 from `c_(j-1)`, so `||P_(-J_(j-1)) W e_(j-1)|| <= b_(e_(j-1))`. So `p_(j-1) <= p_j + d_(e_j) + b_(e_(j-1))`. By Cauchy--Schwarz
`p_0 <= (2.6^2 + 2(m-3))^(1/2) G^(1/2) <= 1.5 eps`. All single numbers `b_v, d_v` are at most `G^(1/2) <= eps/2`.

*(ii) So the wave at rest has that scale too.* Let `N` be the half circle `Re z > 0`. As `|z - 1| >= 1` outside `N`, `||(1 - P_N) W f|| <= b_f`. The point `c_(m-1) = - exp(i pi/(2^m - 1))` has distance at least 1 from `N`, so `||P_N W e_(m-1)|| <= b_(e_(m-1))`. By (3),
`||(1 - P_(sqrt J_0)) S W e_0|| = p_0`, and `S W e_0 = s W e_(m-1) - s W f + (S W - W T) e_0`. As `N` without `sqrt J_0` is `N` without `J_(-1)`,

    s ||P_(N \ J_(-1)) W f|| <= p_0 + d_(e_0) + s b_(e_(m-1)).

As `b_(e_(m-1)) + b_f <= (2 G)^(1/2) <= 0.71 eps`, we get `q_1 := ||(1 - P_(J_(-1))) W f|| <= 2^(1/2) (p_0 + d_(e_0)) + b_(e_(m-1)) + b_f <= 3.54 eps`.

*(iii) But a wave at rest has no scale.* `S W f = s W f + s W e_(m-1) + (S W - W T) f`. The same argument shows, for `i >= 1` and `q_i := ||(1 - P_(J_(-i))) W f||`,

    q_(i+1) <= 2^(1/2) (q_i + d_f) + b_(e_(m-1)) + b_f.

So `q_2 <= 6.43 eps` and `q_3 <= 10.52 eps`. The arcs `J_(-1)` and `J_(-3)` are disjoint, and `||W f|| = 1`. So `(1 - q_1^2) + (1 - q_3^2) <= 1`, that is
`1 <= q_1^2 + q_3^2 <= 123.3 eps^2`. But `eps^2 = m G <= 1/125`, a contradiction. So `m G > 1/125`.

**5.** Let `psi` be a representation of `BS(1,2)` of the same size `k` as `phi`. With `W = 1` in the definition, `sum_s ||phi(s) - psi(s)||^2 >= E(phi)`. For the matrices of part 4, `E(phi)/k >= 1/(125 m (m+1))` and `D(phi)/k <= 71 * 4^(-m)`. Take square
roots. QED
