---
rg: 2
id: gem-rooms-draw-lots-without-commuting-pf
kind: route
title: Count how often a room is the highest of many by a telescoping trace, and let a random unitary matrix of the smaller algebra count sizes
target: gem-rooms-draw-lots-without-commuting
requires: []
---
`tau` = average of the diagonal, `<u,v> = tau(u* v)`, `|v|^2 = <v,v>`, `||v||` = worst-vector norm. `h_k = s_k e_k s_k`, `s_k` unitary, `s_k^2 = 1`.

## A. Three rooms

Let `S = e_1 + e_2 + e_3`. Fix `k`.

*The swap.* Conjugation by `s_k` exchanges `e_k` and `h_k` and keeps `e_k + h_k`. So `tau(e_k (e_k+h_k)^-1) = tau(h_k (e_k+h_k)^-1)`. The sum of the two is `1`, so each is `1/2`.

*The comparison.* For `j != k` let `Y = h_k - 2 e_j` and `p` be as assumed. Then `Y = pYp + Z` with `pYp >= 0` and `Z = (1-p)Y + pY(1-p)`, of rank at most `2 e d`. Take the average of
`h_k = 2 e_j + Y` over the two `j != k`. So `e_k + h_k = C + Z'` with `C >= S` and `Z'` self-adjoint of rank at most `4 e d`.

*Few directions cost little.* The matrices `X = e_k^(1/2) (e_k+h_k)^-1 e_k^(1/2)` and `X' = e_k^(1/2) C^-1 e_k^(1/2)` have eigenvalues in `[0,1]`, since `e_k <= e_k + h_k` and `e_k <= S <= C`. So `||X - X'|| <= 1`. As
`U^-1 - V^-1 = U^-1 (V-U) V^-1`, the rank of `X - X'` is at most `4 e d`. So `|tau(X - X')| <= 4e`. Inversion reverses the order of positive matrices, hence

    1/2 = tau(X) <= tau(X') + 4e <= tau(e_k S^-1) + 4e.

*Three times one half.* Add up over `k = 1, 2, 3`: `3/2 <= tau(S S^-1) + 12 e = 1 + 12 e`. So `e >= 1/24`. QED

**Every factor above 1 is enough** (this remark and its proof are from the review). Let there be `n >= 3` rooms, `1 < R <= n-1`, and `p (h_k - R e_j) p >= 0` in place of the factor 2. Then `e >= (R-1)/(4(n-1)(R+1))`.
*Proof.* Let `S` be the sum of all `e_k` and `r = R/(n-1) <= 1`. The average over the `n-1` rooms `j != k` gives `e_k + h_k = C + Z'` with `C >= e_k + r(S - e_k) = rS + (1-r)e_k >= e_k` and `rank Z' <= 2(n-1) e d`. As before, `1/2 <= tau(e_k (rS + (1-r)e_k)^-1) + 2(n-1)e`. With
`x_k = S^(-1/2) e_k S^(-1/2)` this trace is `tau(g(x_k))` for `g(x) = x/(r + (1-r)x)`, which is concave on `[0,1]`. The `x_k` add up to `1`, so by Jensen's inequality the average over `k` of `tau(g(x_k))` is at most `g(1/n) = 1/(1+R)`. So `1/2 <= 1/(1+R) + 2(n-1)e`. QED

## Two lemmas on spectral projections

Let `(g_s)` and `(q_t)` be the spectral projections of two self-adjoint matrices `y = sum s g_s` and `x = sum t q_t`.

**Lemma 1.** Let `D = sum of g_s q_t over t <= s`. Then `|D|^2 = Prob(x <= y)`, and `|D* D| <= sqrt(2) |D|`.        (2)

*Proof.* The `g_s q_t` are perpendicular to each other, and `|g_s q_t|^2 = tau(g_s q_t)`. This is the first claim. Look at `D* D` as a block matrix with respect to `(q_t)`. For `t <= t'` its block is `q_t (sum of g_s over s >= t') q_t' = q_t D q_t'`. So on and above the diagonal `D* D` has the same blocks as `D`.
Below the diagonal it has the adjoint blocks. So `|D* D|^2 <= 2 |D|^2`. QED

(`D` itself may have a large worst-vector norm. Lemma 1 says that this does no harm.)

**Lemma 2.** Let `E_s` be projections with sum `1`, and `q(s)` projections that grow with `s`. Then `G = sum_s q(s) E_s q(s)` has `|G|^2 <= 3`.

*Proof.* For `s < t` we have `q(s) q(t) = q(s)`, so the product of the terms for `s` and `t` has the trace `tau(q(s) E_s q(s) E_t) >= 0`. The sum over all `t > s` is at most `tau(q(s) E_s q(s)) <= tau(E_s)`, and the sum over `s` at most `1`. The pairs with `s > t` give the same, and the pairs with `s = t` at most `1`. QED

## B. Many rooms

Let `s` run through the finitely many eigenvalues of all `e_k`. Write `E_k(s) = 1_(e_k = s)`, `A_k(s) = 1_(e_k < s)`, `q_k(s) = 1_(h_k <= s)`. A family `(v(s))_s` of matrices is one long vector, `|v|^2 = sum_s |v(s)|^2`. For example `|E_k| = 1`.

**Step 1: the swap gives 1/2.** Let `P_k = sum_s tau(E_k(s) q_k(s)) = |q_k E_k|^2`. Draw `(s,t)` with probability `tau(1_(e_k = s) 1_(h_k = t))`. Conjugation by `s_k` shows that `(s,t)` and `(t,s)` are equally likely. So
`t <= s` has probability at least `1/2`, that is, `P_k >= 1/2`.

**Step 2: the hotel beats all other rooms.** Let `j != k`, and let `D` be the matrix of Lemma 1 for `x = h_k`, `y = e_j`. So `|D|^2 <= q`. We have `(1 - A_j(s)) q_k(s) = (1 - A_j(s)) D q_k(s)`: both sides are the sum of `1_(e_j = s') 1_(h_k = t)` over `t <= s <= s'`. Hence

    |(1 - A_j) q_k E_k|^2 <= sum_s |D q_k(s) E_k(s)|^2 = tau(D* D G) <= |D* D| |G| <= sqrt(2q) sqrt(3) = sqrt(6q),

with `G` from Lemma 2. Let `A(s)` be the average of `A_1(s), ..., A_n(s)`. The average of the `(1 - A_j) q_k E_k` over all `j`, with `j = k` too, has length at most `1/n + (6q)^(1/4)`. So

    P_k = <E_k, q_k E_k> <= <A E_k, q_k E_k> + 1/n + (6q)^(1/4) <= |A E_k| sqrt(P_k) + 1/n + (6q)^(1/4).

Divide by `sqrt(P_k) >= sqrt(1/2)`: `sqrt(P_k) <= |A E_k| + sqrt(2)/n + sqrt(2) (6q)^(1/4)`.

**Step 3: few are the highest.** Number the values of `s` as `s_1 < ... < s_m`, and let `D_i = A(s_i)` for `i <= m`, `D_(m+1) = 1`. Then `D_1 = 0`, and `D_(i+1) - D_i` is the average over `k` of `E_k(s_i)`. So

    average over k of |A E_k|^2 = sum_i tau( (D_(i+1) - D_i) D_i^2 ).

Klein's inequality says `tau(f(V)) - tau(f(U)) >= tau((V-U) f'(U))` for a convex function `f`. Take `f(x) = x^3/3` on `[0,1]`. The sum is at most `sum_i tau(f(D_(i+1)) - f(D_i)) = tau(f(1)) - tau(f(0)) = 1/3`.
(Klein's inequality in one line: in eigenbases `v_a` of `V` and `u_b` of `U` the difference of the two sides is the average over `a` of the sums over `b` of `|<v_a,u_b>|^2` times `f(x_a) - f(y_b) - (x_a - y_b) f'(y_b) >= 0`.)

**The end.** Some `k` has `|A E_k|^2 <= 1/3`. For this `k` we get `sqrt(1/2) <= sqrt(1/3) + sqrt(2)/n + sqrt(2) (6q)^(1/4)`. As `sqrt(1/2) - sqrt(1/3) > 1/8`, this is the claim. For `n >= 12` we have `sqrt(2)/n < 1/8`. QED

## C. Almost inside means smaller

`M_d` with `<u,v>` is a Hilbert space `L`. For a projection `T` of `L` and a matrix `g`, `Tr(T g)` is the sum of `<v, g v>` over an orthonormal basis `v` of the range of `T`. If this range is an algebra `N`, then `Tr(T g) = tau(g k_N)`.

*Facts on `k_N`.* `N` is a direct sum of blocks; block `i` consists of all `n_i x n_i` matrices, each repeated `m_i` times. Its matrix units have length `sqrt(m_i/d)`, so `k_N = d n_i/m_i` on block `i`. So `k_N` is in the centre of `N`. Let `u` be a random unitary matrix of `N` (Haar measure). The average of the projections `|u><u|` of
`L` commutes with multiplication by unitary matrices of `N` from both sides. So on block `i` it is a multiple of the projection to the block, and comparing traces gives the factor `m_i/(d n_i)`. So the average of `|u><u|` is **`k_N^-1 E_N`**.        (3)

Let `g_s = 1_(k_N = s)` and `q_t = 1_(k_P = t)`, central projections of `N` and `P`. Let `c_2 = c - E_N(c)`. Then `|c - c_2| <= b`, `||c_2|| <= 2`, and `c_2` is perpendicular to `N`, so `N` and `N c_2` are perpendicular.

**The count.** For `t <= s`:

    mean |E_P(u g_s) q_t|^2 + (1/4) mean |E_P(u g_s c_2) q_t|^2  <=  tau(g_s q_t).

*Proof.* Let `F` be the projection of `L` to `P q_t`, that is, `F(v) = E_P(v) q_t`. By (3) the average of `|u g_s><u g_s|` is `1/s` times the projection `T` to `N g_s`. So the first mean is `Tr(F T)/s`. Let `R` be multiplication by `c_2` from the right. The average of `|u g_s c_2><u g_s c_2|` is `R T R*/s`, and `R T R* <= 4 T'` with the projection `T'` to `N g_s c_2`.
The ranges of `T` and `T'` are perpendicular, and both lie in `g_s L`. So the left side is at most `Tr(F g_s)/s = tau(g_s k_P q_t)/s = (t/s) tau(g_s q_t)`.

**What is left for `c_2`.** As `q_t` lies in `P`, `E_P(v) q_t` and `(v - E_P(v)) q_t` are perpendicular. As `u` commutes with `g_s`, `|u g_s q_t|^2 = tau(g_s q_t)`. So the count says

    (1/4) |g_s c_2 q_t|^2 <= mean |(1-E_P)(u g_s) q_t|^2 + (1/4) mean |(1-E_P)(u g_s c_2) q_t|^2.

Add up over all `t <= s`. On the right we may add up over all `s, t`. The sum over `t` removes `q_t`. The sum over `s` removes `g_s`: replacing `u` by `u` times a sum of `+g_s` or `-g_s` does not change the average, so mixed terms for different `s` cancel. Hence

    sum over t <= s of |g_s c_2 q_t|^2  <=  4 mean |(1-E_P)(u)|^2 + mean |(1-E_P)(u c_2)|^2.        (4)

The first term is at most `4 a^2`. Let `c_3 = E_P(c_2)`, so `||c_3|| <= 2`. Every matrix in `N` of norm at most `1` is an average of unitary matrices of `N`, so it has distance at most `a` from `P`. This holds for `E_N(c)`, so `|c_2 - c_3| <= 2a`. And `u c_2` has at most the distance
`|u (c_2 - c_3)| + |(u - E_P(u)) c_3| <= 2a + 2a` from `P`. So the right side of (4) is at most `4 a^2 + 16 a^2 = 20 a^2`.

**Back to `c`.** Let `D` be the matrix of Lemma 1 for `x = k_P`, `y = k_N`, and `r = |D|`. We want `r <= 35a + 18b`. As `c_3` is in `P`, it commutes with `q_t`. So `D c_3` is the sum of the `g_s c_3 q_t` over `t <= s`, and by (4)

    |D c_3| <= sqrt(20) a + |c_2 - c_3| <= 6.5 a.

Let `v = c - c_3`. Then `||v|| <= 3` and `|v| <= b + 2a`. By Lemma 1, `|D v|^2 = tau(D* D v v*) <= |D* D| |v v*| <= sqrt(2) r * 3 (b + 2a)`. As `c` is unitary,

    r = |D c| <= 6.5 a + sqrt(4.3 r (b + 2a)).

One of the two terms is at least `r/2`. So `r <= 13a` or `r <= 4 * 4.3 (b + 2a) <= 35a + 18b`. QED

## The main statement

Let `e_k = 1/k_(N_k)`. Conjugation by `s_k` carries `N_k` to `H_k`, so `h_k = s_k e_k s_k = 1/k_(H_k)`. For `j != k` part C, with `N = H_k` and `P = N_j`, says `Prob(h_k <= e_j) = Prob(k_(N_j) <= k_(H_k)) <= (35a + 18b)^2 = q`. Then B gives
`1/8 <= sqrt(2)/n + sqrt(2) 6^(1/4) sqrt(35a + 18b)`, and `sqrt(2) 6^(1/4) < 3`. QED
