---
rg: 2
id: entropy-of-the-marked-walk-shrinks-by-the-resistance-proof
kind: route
title: "Uniform generators make the places of a letter independent; runs of equal type melt into one uniform factor; subadditivity of entropy does the rest"
target: entropy-of-the-marked-walk-shrinks-by-the-resistance
requires: []
---

Notation as in the target. Elements act from the left, `g(vw) = g(v) g|v(w)`, so `(gh)|v = g|h(v) . h|v` and `g|(vv') = (g|v)|v'`. The section of `m_i(q)` at a letter is `m_(i+1)(q)` on `Y_i`, `q` on `F_i`, and 1 on the other letters, and `m_i(q)` fixes all letters. The section of `q in Q` at a letter is 1. Each `m_i` is an injective homomorphism on `Q`. `H` is the Shannon entropy, `H(. | .)` the conditional entropy, `K_i = a_i b_i/(a_i + b_i)`.

For every `i` let `w^i_T = m_i(r_T) q_T ... m_i(r_1) q_1` be the walk on `G_i`, `w^i_0 = 1`, and `H_i(T) = H(w^i_T)`. As the steps are independent and equally distributed, `H_i(s+t) <= H_i(s) + H_i(t)`. So `h_i = lim H_i(T)/T` exists and is finite, and `H_i(T) >= h_i T`. Moreover `H_i(T+1) - H_i(T)` is the mutual information of the first step and `w^i_(T+1)`; it is at least 0, and it does not increase with `T`, since `w^i_(T+2)` is made from `w^i_(T+1)` and an independent step. So `H_i`, extended linearly between the integers, is nondecreasing and concave on `[0, infinity)`.

## 1. The section at one letter

Let `x` be a letter, `z_j = q_j q_(j-1) ... q_1 (x)`. Since `m_i(r)` fixes all letters, `z_j` is the place of `x` before `m_i(r_j)` acts. So

    (1)   w^i_T|x = c_T ... c_2 c_1,     c_j = m_(i+1)(r_j) if z_j in Y_i,   r_j if z_j in F_i,   1 otherwise.

The `q_j` are independent and uniform in `Alt(X)`, which is transitive. So the `z_j` are independent and uniform in `X`, and they are independent of all `r_j`.

Leave out the `j` with blank `z_j`, and divide the others into *runs*, the longest blocks of successive `j` with `z_j` of the same type (`Y_i` or `F_i`). Given all `z_j`, the product of the `c_j` over a run is a uniformly random element of `m_(i+1)(Q)` or of `Q`, and the products of different runs are independent. The types of the runs alternate. Reading from the right, put a first run of type `Y_i`, if there is one at the right end, aside as `s'`; join the following runs in pairs "`F_i`, then `Y_i`"; a run of type `F_i` that is left over at the left end is `s`. So, given all `z_j`,

    (2)   w^i_T|x  has the distribution of  s w' s',

with independent `s`, `w'`, `s'`, where `w'` is distributed like `w^(i+1)_M`, `s` is 1 or uniform in `Q`, `s'` is 1 or uniform in `m_(i+1)(Q)`, and `2M <= N`, where `N` is the number of runs. This distribution depends only on `M` and on the two answers to the question whether `s`, `s'` are there. Call these data `E`. They have at most `4(T+1)` values.

*The mean of `N`.* A run begins at the first `j` with `z_j` not blank, and at each later `j` with `z_j` not blank whose last predecessor that is not blank has the other type. The second event has probability at most `(a_i + b_i)/d . 2 a_i b_i/(a_i + b_i)^2 = 2 K_i/d` for each `j`. So

    (3)   the mean of M is at most  K_i T/d + 1/2.

## 2. Items 1 and 2

By (2), `H(w^i_T|x | E) <= ` mean of `H_(i+1)(M) + 2 log |Q|`. With (3), and since `H_(i+1)` is nondecreasing and concave,

    H(w^i_T|x)  <=  H_(i+1)(K_i T/d + 1/2) + 2 log |Q| + log(4(T+1)).

`w^i_T` is determined by the permutation of `X` and the `d` sections. So there is a constant `C` with

    (4)   H_i(T)  <=  d H_(i+1)(K_i T/d + 1/2) + C log(T+2).

Divide by `T` and let `T -> infinity`: `h_i <= K_i h_(i+1)`. This is item 1.

The right side of (4) is concave in `T`, and the left side is linear between integers, so (4) holds for all real `T >= 0`.

*Item 2.* Let `P = K_1 ... K_k < 1`, `D = d^k`, `l = P/D`. Note `K_i/d < 1`. Apply (4) `k` times: there are constants with

    H_1(T) <= D H_1(l T + C) + C log(T+2).

Let `T_0 = T >= 2`, `T_(j+1) = l T_j + C`. So `T_j <= l^j T + C'`. Let `J` be the smallest number with `l^J T <= 1`. Then `T_J` is bounded, and `log(T_j + 2) <= C''(J - j + 1)` for `j <= J`. So

    H_1(T) <= D^J H_1(T_J) + C sum_(j<J) D^j log(T_j + 2) <= C''' D^J.

`J <= 1 + log T / log(1/l)`, so `D^J <= D T^c` with `c = log D / log(1/l) = log D / log(D/P) < 1`.

So `h_1 = 0`. For a random walk on a countable group whose step has finite entropy, asymptotic entropy 0 is equivalent to the triviality of the Poisson boundary, that is, all bounded harmonic functions are constant (Kaimanovich and Vershik, *Random walks on discrete groups: boundary and entropy*, Ann. Probab. 11 (1983); Derriennic 1980). The steps `m_1(r) q` include all elements of `Q` and of `m_1(Q)`, which generate `G_1`, also as a semigroup, since both are finite groups. A countable group that has such a walk with trivial Poisson boundary is amenable (Furstenberg; also in the paper of Kaimanovich and Vershik). QED

## 3. Item 3

**(5)** *For every `n >= 0`, every `i` and every `v in X^n`:* `H(w^i_T|v) <= K_i K_(i+1) ... K_(i+n-1) h_(i+n) T / d^n + o(T)`.

*Proof.* For `n = 0` this is the definition of `h_i`. Let `n >= 1`, `v = x v'`, and assume (5) for `n - 1`. By (2), given `E`, the element `w^i_T|v = (w^i_T|x)|v'` has the distribution of

    (s w' s')|v' = s|w'(u) . w'|u . s'|v',     u = s'(v').

The sections of `s` and `s'` are elements of `Q`, of some `m_j(Q)`, or 1; so there are at most `R` possibilities for each of them, with `R` independent of `T`. And `u` is independent of `w'` and has at most `d^(n-1)` values. So

    H(w^i_T|v | E = e) <= max over u of H(w^(i+1)_M|u) + 2 log R + log d^(n-1).

By (5) for `n - 1`, for each `t > 0` there is `C_t` such that the maximum is at most `(A + t) M + C_t` for all `M`, with `A = K_(i+1) ... K_(i+n-1) h_(i+n) / d^(n-1)`. Take the mean over `E`, use (3), and add `H(E) <= log(4(T+1))`. Since `t` is arbitrary, (5) follows. QED

Now let `K_1 ... K_k = 1`. By item 1, for `n >= 1` and any multiple `n' >= n` of `k`,

    h_1 <= K_1 ... K_n h_(n+1) <= K_1 ... K_n' h_(n'+1) = h_1.

So `K_1 ... K_n h_(n+1) = h_1` for every `n`, and (5) says `H(w_T|v) <= h_1 T/d^n + o(T)` for all `v in X^n`. On the other hand `w_T` is determined by its permutation of `X^n` and its sections at the words of `X^n`, so

    h_1 T <= H(w_T) <= log((d^n)!) + H( (w_T|v)_(v in X^n) ) <= log((d^n)!) + sum_v H(w_T|v) <= h_1 T + o(T).

So all these are equal up to `o(T)`. In particular the sum of the entropies `H(w_T|v)` is larger than the entropy of all sections together by at most `o(T)`, and each `H(w_T|v)` is `h_1 T/d^n + o(T)`. The mutual information of two of the sections is at most this difference: for random variables `A_1, ..., A_r` we have `H(A_1, ..., A_r) <= H(A_1, A_2) + H(A_3) + ... + H(A_r)`. If `h_1 = 0`, then `G_1` is amenable, as in Section 2. This proves item 3. QED
