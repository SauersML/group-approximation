---
rg: 2
id: gain-of-a-second-peak-is-local-proof
kind: route
title: "Write down the passage times on a ring with bounded cost per vertex and replace the outside by a tangent; exchange clusters; release a trunk; speed up a ring; follow the gain while one load grows"
target: gain-of-a-second-peak-is-local
requires:
  - labellings-with-few-peaks-grow-in-balance
---

Two facts are used throughout. `U = sum_v s_v w_v`, and `s_v = dU/dw_v` for almost all weights. For fixed other weights `U` is concave in any group of weights, because it is a sum of minima of sums of weights.

## 1. Bounded energy

Fix the weights outside `B`, and let `U_0` be the value of `U` for `w = 0` on `B`.

*Upper bound.* On the part where `2^(i_v) <= s_v < 2^(i_v + 1)` for all `v` in `B`, concavity gives `U_0 <= U(w) - sum_B s_v w_v`. So the integral of `e^(-U)` over the weights in `B` on this part is at most `e^(-U_0) prod_B 2^(-i_v)`. The sum of `prod 2^(-i_v)` over all `(i_v)` with `sum i_v >= X` is at most `e^(-X/3)` if `X >= C |B|`.

*Lower bound.* For `w = 0` on `B` all of `B` has one time `t_0`, which is 0 if `B` contains a source. Let `b_0` be that source, or else a vertex at which `B` is reached. Take a spanning tree of `B` with root `b_0`: a trunk of at most `C r` vertices that contains the boundary ring, and dyadic branches. Let `a_v` be the size of the subtree of `v` in `B`, plus `N` on the trunk. In `B`, `T_v` is at most `t_0` plus the weights on the tree path. Outside, times exceed their values for `w = 0` on `B` by at most the weight of the trunk: replace the way through `B` by its last exit. So `U <= U_0 + sum_B a_v w_v`, and the integral is at least `e^(-U_0) prod_B 1/a_v`. At scale `2^j` there are at most `C (r/2^j)^2` branches of at most `C 2^j` vertices with `a_v <= C 4^j`, and `sum_j j 2^(-j)` is finite. So `sum_B log a_v <= C r^2 + C r log N <= C r^2`.

Divide, with `X` a large multiple of `r^2`. QED

## 2. Locality

Put `S = {0}`, `S' = {0,z}`. For fixed weights outside `B` let `O` be the outside, `P(b,v)` the least weight of a path from `b` to `v` through `O` without the weight of `b` (for a vertex `v` of `W` also without the weight of `v`, so that `P` depends only on the weights outside `B`), and

    Phi(t) = sum_{v in O} min_{b in W} (t_b + P(b,v)).

`Phi` is concave and increasing. Its gradient at `t = T_W` is `lam_b`, the number of `v` in `O` whose tree path leaves `B` for the last time at `b`; so `lam_b <= s_b` and `sum lam_b = |O|`. `H(S)` is the integral of `exp(-sum_B T_v - Phi(T_W))`.

*Good weights.* By item 1 for a box of side `4r`, one of about `r` concentric rings `W` with `k = |W|` satisfies `sum_W log2(2 s_b) <= C k`. By balance (item 1 of the other page with `u = k`) also `sum_W s_b w_b <= C k`. And `U <= 3N`, because `U` is homogeneous of degree 1 in the weights and so has the Gamma law with parameter `N`. All this has `Q_{S'}`-probability at least `1/2`. So for one fixed `W` it has probability at least `1/(C r)`. Such weights are called good.

*Codes.* Let `i_b` be the integer with `s_b <= 2^(i_b) < 2 s_b`, and `j_b` the integer part of `2^(i_b) T_b`. Good weights have at most `e^(C k + C log n)` codes `(i,j)`:
- `sum i_b <= C k` leaves `e^(C k)` choices for `i`;
- the first `j_b` is at most `6 N^2`;
- for neighbours `b', b` on `W` we have `T_{b'} - w_{b'} <= T_b <= T_{b'} + w_b`. So `j_b` differs from `2^(i_b - i_{b'}) j_{b'}` by at most `m_b = C (1 + s_b)(1 + s_b w_b + w_{b'})`, and `sum log(1 + m_b) <= C sum_W (1 + log s_b + s_b w_b) <= C k`. At most `C^k e^(2X)` integer sequences have `sum log(1 + |m_b|) <= X`.

*One code.* Fix the outside weights and a code that occurs. Let `T'` be the times on `W` of one good point with this code, and `lam'` its loads. For every good point with this code `|T_b - T'_b| <= 2^(-i_b)`, and the loads of both points are at most `2^(i_b)`. Let `L(t) = Phi(T') + sum lam'_b (t_b - T'_b)`. By concavity `L >= Phi` everywhere. On this code `L(T_W) <= Phi(T') + k <= Phi(T_W) + 2k`. So the part of this code in the inner integral for `S'` is at most

    e^(2k) INT exp(-sum_B T^{S'} - L(T^{S'}_W))
      <= e^(2k) R INT exp(-sum_B T^S - L(T^S_W))
      <= e^(2k) R INT exp(-sum_B T^S - Phi(T^S_W)),

where `R` is the supremum of the quotients `H_{lam,P}(S')/H_{lam,P}(S)`. The loads `lam'` satisfy `sum log(1 + lam'_b) <= C k`. The last line is the inner integral for `S`. Sum over the codes and integrate over the outside: `H(S') <= C r e^(C k + C log n) R H(S)`. As `r >= C log n`, this is the claim. QED

## 3. The exchange

Let `t_1, t_2` be the two families, `m = min(t_1,t_2)` and `M = max(t_1,t_2)` on `V`. The *kind* of `v` is the family of its smaller time.

*Links.* An inner `v` with a neighbour `u` such that `M(u) < m(v)` makes no links. Any other inner `v` goes through its neighbours `u` with `m(u) < m(v)` in the order of `m` and links to each, up to the first one of its own kind. If it has no neighbour `u` with `M(u) < M(v)` and is not yet linked to one of the opposite kind, it goes on through those with `m(u) < M(v)`, up to the first of the opposite kind. A vertex with time 0 in a family needs no witness in that family. Every vertex of `V` that is not inner is linked to all its neighbours in `V`. `D` is the cluster of `z`.

*Nothing changes.* The exchange keeps `m` and `M`. Both ends of a link are in `D` or neither, so on links "of the same kind" stays true or false. The links of `v` depend only on these data, so they stay the same, and so does `D`.

*Conditions stay true.* Let `v` be inner, with smaller time in family `a` and larger time in `b`. It needs a neighbour with `t_a(u) < m(v)`, and one with `t_b(u) < M(v)`. If `M(u) < m(v)` for some `u`, this serves for both before and after. Otherwise a witness for `a` has `m(u) < m(v)` and the kind of `v`, and the first list ends with one. A witness for `b` either has `M(u) < M(v)`, which serves before and after, or `m(u) < M(v)` and the opposite kind, and then `v` is linked to one. For `z` the family in which it has time 0 changes with the exchange, and in that family it needs no witness, before and after. If `D` is inner, a vertex that is not inner has no link to `D`, so none of its neighbours in `V` is exchanged. Exchanging twice gives the first pair back. QED

## 4. Release

Fix a run `g` of `L` vertices, and multiply the weights on `g` by `q`. Let `b` be a further source. A vertex below `b` gains at least `T_{p(b)}`. Any other vertex loses at most `q - 1` times the weight of `g` on its path. In all, `U` changes by at most

    - s_b T_{p(b)} + (q - 1) sum_{v in g} (s_v - s_b) w_v
      <= - s_b T_{p(b)} + s_b sum_{v in g} w_v <= 0.

The Jacobian is `q^L`. So `H(S + b) >= q^L H(S) Q_S(Omega with this g)`. There are at most `4 N 3^L` runs; take the likeliest one. QED

## 5. The price of a ring

Let `theta` be the least time on the ring, and let `O` be the set of vertices outside the ring, so `|O| >= N/2`. Lower the weights on `A` to `w/(1 + N w)`. Then all of `A` is reached by time `|A|/N`. The old path to a vertex `v` of `O` met the ring at a time at least `theta`. So `T_v` falls by at least `theta - |A|/N`. By item 2 of `labellings-with-few-peaks-grow-in-balance` with `kappa = N` and `u = n`, with probability at least `1 - e^(-n)`,

    |O| (theta - |A|/N) <= L n + n,   so   theta <= C' L n/N.

So with probability at least `1/3` a tree path with at least `n/8` vertices ends by time `C' L n/N`. Let `F` be the maximum over `b` of `s_b T_{p(b)}`, or 1 if that is larger, and let `v_1, v_2, ...` be this path, with times `T_j`. Use balance (item 1 of that page) with `u` of order `log n`, for the path and for all single vertices.

- By balance the sum of `s_v w_v` over the path is at least `c n`, and each term is at most `C log n`.
- The terms up to the last one with `T_{j-1} <= F/N` add up to at most `F + C log n`, because `s_v <= N`.
- Among the later terms at most `log2(N theta/F) + 1` have `T_j > 2 T_{j-1}`.
- For all others `s_v w_v <= F w_v/T_{j-1} <= 2 F log(T_j/T_{j-1})`.

So `c n <= F (1 + 2 log+(C' L n/F)) + C (log n)^2`, and this gives `F >= c n/(1 + log L)`. By Shmalo's Lemma 2.2 the sum of `H({x,b})/H({x})` over `b` is at least `E e^F`. Take the best `b`. If `log L` is so large that `log N` matters here, the known bound `G(n) >= c n/log n` is already better. QED

## 6. One heavy vertex

Put `q = lam/M >= 9`, so `s = log(q/3)`. All means are under the law with source 0 and load `lam`. Here `s_v` is the mass at and below `v`.

*Length of the path to `b`.* Let `L` be the number of vertices above `b` on the tree path from 0 to `b`. For these `s_v <= s_b + M <= (1 + 1/q) s_b`, because `s_b >= lam`. If `L >= l >= 1`, take the `l` of them next to `b`. Item 4, with `|B|` for `N`, gives

    l log(q/3) - log(4|B|) + log Q(L >= l) <= g,   so   Q(L >= l) <= 4|B| e^g (q/3)^(-l) = e^h (q/3)^(-l).

As `q/3 >= 3`, summing over `l` gives `E L <= h/log(q/3) + 5/2`.

*Work at `b`.* On the path to `b`, with `b` included, `s_v >= lam`. So `lam T_b` is at most the sum of `s_v w_v` over the path, a connected set of `L + 1` vertices through 0. Balance (item 1 of `labellings-with-few-peaks-grow-in-balance`) holds with any masses `m_v >= 1`: in its proof the bound `U(w') - U(w) <= (lambda - 1) sum_A s_a w_a` stays true when `s_a` is the mass at and below `a`. So for every `u > 0` the sum is at most `10 (L+1) + 2u` except with probability `e^(-u)`, and

    E[lam T_b] <= 10 (E L + 1) + 2 <= 10 h/log(q/3) + 37.

*Change of the gain.* The derivative of `log H(S)` in `log lam` is `-E_S[lam T_b]`. So for every `a` the gain of `a` has the derivative `E_{0}[lam T_b] - E_{0,a}[lam T_b] <= E_{0}[lam T_b]`. As a maximum of finitely many smooth functions `g` is locally Lipschitz and has the same bound for almost every `lam`. Hence

    dh/ds <= 10 h/s + 37,   that is   (h s^(-10))' <= 37 s^(-10).

Integrate from `s_0 = log 3`, where `lam = 9M`: `h(s) <= (s/s_0)^10 (h(s_0) + (37/9) s_0)`, and `(37/9) log 3 < 5`. For the last remark of item 6, `s = log(1/(3 C eps^2)) <= 2 log(1/eps)`. QED
