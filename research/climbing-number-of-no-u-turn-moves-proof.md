---
rg: 2
id: climbing-number-of-no-u-turn-moves-proof
kind: route
title: "Count the streets that are lower on arrival than on departure: half of all street ends, but at most one at a crossing without a rise; stacked intervals show that the count is exact"
target: climbing-number-of-no-u-turn-moves
requires:
  - no-one-way-streets-for-sl2z
---

"Most `x`" means: outside a set of weight at most `C eps`, where `C` depends on `(G, P)` only. A word of bounded length in the moves and their inverses changes the weight by at most `C eps`. So a relation that holds for most `x` also holds for most `x` at the images of `x` under finitely many words. In an exact action on a finite set with the uniform weight all errors are 0. The only fact taken from `no-one-way-streets-for-sl2z` is the construction in its proof of Corollary 1, for item 4 below.

## Theorem 1

1. `h(px) > h(x)` means `h(p^(-1) y) < h(y)` for `y = px`. So `rises(h)` and `falls(h)` differ by at most `C eps`, and `kappa = 1`.

2. Write each `p` in `P` as a product of at most `a` elements of `P'`. If each `p` acts by this word, an `eps`-action of `(G, P')` becomes a `C eps`-action of `(G, P)`. If `h(px) > h(x)`, then on the way from `x` to `px` some move of `P'` gives a rise. So `rises_P(h) <= a|P| rises_(P')(h) + C eps`. In the same way `falls_(P')(h) <= b|P'| falls_P(h) + C eps`, if each element of `P'` is a product of at most `b` elements of `P`. Therefore `kappa(G, P') >= kappa(G, P)/(ab|P||P'|)`, and the same with `P` and `P'` exchanged. For `Z/3` with one move, a function with a fall on an orbit of three points has at least one rise there and at most two falls, and `h = 0, 1, 2` has one of one kind and two of the other. With both generators use 1.

3. If `S = G`, then `P` and the union of `P` and `P^(-1)` generate the same semigroup `G`. Use 1 and 2.

4. Let `Q` be the amenable quotient. Since the image of `S` is not a group, there is `p` in `P` such that the inverse of its image is not in the image of `S`. The proof of Corollary 1 of `no-one-way-streets-for-sl2z` gives for every `eps` an `eps`-action of `Q`, hence of `G`, and a function `h` with `h(qx) <= h(x)` for most `x` and all `q` in `P`, and `h(px) < h(x)` for most `x`. So `rises(h)` is small and `falls(h)` is close to 1 or larger.

5. If `kappa > 0`, then `falls(h) <= (rises(h) + eta)/kappa`, and `(G, P)` has no one-way streets. Let `kappa = 0`, and let `n >= |P|`. There are `eta > 0` and, for arbitrarily small `eps`, `eps`-actions `X` with functions `h` such that `rises(h) < falls(h)/n - eta`. So `falls(h) > n eta`. Let `K` be the least integer with `K falls(h) >= 1`; it is bounded in terms of `n` and `eta`. The set `X^K` with the product weight and the diagonal moves is a `CK eps`-action. Choose `eps` after this bound for `K`, so that `K eps < 1/n`. Let `H` order its points lexicographically by `(h(x_1), ..., h(x_K))`. A rise of `H` needs a rise of `h` at some coordinate, so `rises(H) <= K rises(h) <= K falls(h)/n <= (1 + |P|)/n`. Let `p` be a move with the largest weight `f` of falls of `h`, and let `g` be the weight of its rises. Then `f >= falls(h)/|P|` and `g <= falls(h)/n <= f`. The first coordinate at which `h` changes under `p` is a fall with weight

    f (1 - (1-f-g)^K)/(f+g)  >=  (1/2)(1 - (1-f)^K)  >=  (1/2)(1 - exp(-1/|P|)).

So for `n -> infinity` the rises of `H` tend to 0 and its falls do not: there are one-way streets.

## Theorem 2, lower bound

**One crossing.** Let `d >= 3`, and let `i_1, ..., i_d` and `o_1, ..., o_d` be real numbers. A *step* is a pair `(j, l)` with `j != l`; it is a rise if `o_l > i_j`, a fall if `o_l < i_j`, and flat otherwise. Let `R` and `F` be the numbers of rises and falls. Call `j` *plus*, *minus* or *zero* if `i_j - o_j` is positive, negative or zero, and let `D` be the number of plus minus the number of minus.

**Lemma.** Let `K = floor(d/2)`, `k = floor((d-1)/2)`, `c = k/(7k+4)` and `lambda = (1+c)K/2`. Then `R - cF + lambda D >= 0`. Equality holds only in two cases: all steps are flat and all `j` are zero; or there is no zero, no flat step, the number of minus is `K` or `K+1`, and there is exactly one rise among the two steps `(j,l), (l,j)` for each pair of minus and no other rise.

*Proof.* Let `n` be the number of `j` that are not plus, and `z` the number of zeros. So `D = d - 2n + z`. Take `j != l`, both not plus, and suppose that neither `(j,l)` nor `(l,j)` is a rise. Then `i_j >= o_l >= i_l >= o_j >= i_j`. So all four numbers are equal, both are zero, and both steps are flat. Let `e` be the number of these pairs; `e <= z(z-1)/2`. All other pairs of not-plus elements have a rise. Hence `R >= n(n-1)/2 - e` and `R + F <= d(d-1) - 2e`, and

    R - cF = (1+c)R - c(R+F) >= (1+c) n(n-1)/2 - c d(d-1) - (1-c)e.

Put `g(n) = (1+c) n(n-1)/2 - c d(d-1) + lambda(d - 2n)`. The choice of `c` and `lambda` gives

    g(n) = (1+c)(n-K)(n-K-1)/2.                                                        (1)

Indeed the coefficients of `n^2` and `n` agree, and the constant terms agree if `c d(d-1) = (1+c)K(d-K-1)/2`. Since `c/(1+c) = k/(8k+4)`, this says `4(2k+1) K(d-K-1) = 2k d(d-1)`. For `d = 2K` we have `k = K-1`, and both sides are `4K(K-1)(2K-1)`. For `d = 2K+1` we have `k = K`, and both sides are `4K^2(2K+1)`. By (1), `g(n) >= 0` for all integers `n`. It remains to show

    g(n) + lambda z - (1-c) z(z-1)/2 >= 0.                                             (2)

If `z <= K+1`, then `lambda z - (1-c)z(z-1)/2 >= (z/2)((1+c)K - (1-c)K) = czK >= 0`.
If `z >= K+1`, then `n >= z >= K+1` and `g(n) >= g(z)`, so the left side is at least

    g(z) + lambda z - (1-c)z(z-1)/2 = c z(z-1) - c d(d-1) + lambda(d-z) = (d-z)(lambda - c(d+z-1)).

This is 0 for `z = d`. For `z <= d-1` it is positive, because `lambda > c(2d-2)`: this says `K/2 > (2d-2)k/(8k+4)`, and the right side is `(K-1)/2` for `d = 2K` and `K^2/(2K+1)` for `d = 2K+1`.

*Equality.* We have `c > 0`. By the above `z = 0` or `z = d`. If `z = d`, then `e = d(d-1)/2`, and all steps are flat. If `z = 0`, then `e = 0`, `n` is `K` or `K+1`, `R = n(n-1)/2` and `R + F = d(d-1)`. QED

**All crossings.** Take an `eps`-action of `G_d` and `h : X -> R`. For `y` in `X` put `i_j = h(r^j y)` and `o_j = h(s r^j y)`, `j` modulo `d`. For most `y` the move `s r^m` sends `r^j y` to `s r^(j+m) y`. So the step `(j, j+m)` compares `h` at `x = r^j y` and at `s r^m x`, and all moves at all `r^j y` occur once. Sum the lemma over `y` with the weights. The sum of `R` is `d rises(h)` and the sum of `F` is `d falls(h)`, up to `C eps`. The sum of `D` is `d` times the mean of `sgn(h(y) - h(sy))`. Since `s` almost preserves the weight and `s^2 = 1` for most `y`, this mean is at most `C eps` in absolute value. So `rises(h) >= c falls(h) - C eps`, and `kappa(G_d, P_d) >= c`.

**The number is not reached.** Let `G_d` act on a finite set, and let `rises(h) = c falls(h)`. Then equality holds in the lemma at every `y`. In the first case of equality the sum of `i_j - o_j` over `j` is 0. In the second case it is positive: let `J_j` be the closed interval between `i_j` and `o_j`. If `j` is minus and `l` is plus, then `o_l < i_j` and `o_j < i_l`, so `J_j` lies in the interior of `J_l`. If `j` and `l` are both minus, then one of the steps between them is a fall, say `o_l < i_j`, so `J_j` and `J_l` are disjoint. There is at least one plus, since `K + 1 < d`. So the lengths of the minus intervals add up to less than the length of one plus interval. But the sum of `h(y) - h(sy)` over all `y` is 0. So the second case never occurs, and `falls(h) = 0`.

## Theorem 2, examples

We build a finite set with an action of `G_d`. A *crossing* has `d` places, and `r` permutes them cyclically. A *street* joins two places, and `s` exchanges them. Each street carries an interval `J = [a, b]`, `a < b`. One of its places is its plus end, with `h = b`, the other its minus end, with `h = a`. So at a crossing a street with its plus end there has `i = b`, `o = a`, and a street with its minus end there has `i = a`, `o = b`.

*A splitting of type `(p, q)`*, `p + q = d`: a crossing with the plus ends of `p` streets that have the same interval `J`, and the minus ends of `q` streets whose intervals are disjoint and lie in the interior of `J`. The steps between two plus are falls. So are the steps between a plus and a minus. Of the two steps between two minus one is a rise and one is a fall. So there are `q(q-1)/2` rises, and all other steps are falls.

*Layers.* If `d = 2K`, use `N` layers of type `(K, K)`. If `d = 2K+1`, use `2N` layers, of types `(K, K+1)` and `(K+1, K)` in turn. Start with `M` streets with the interval `[0, 1]`, where `M = K^N` or `M = (K(K+1))^N`. In a layer of type `(p, q)` take the streets made by the layer before. For each interval `J` that occurs choose `q` disjoint intervals in its interior, divide the streets with the interval `J` into groups of `p`, and let the plus ends of each group be at one splitting of type `(p, q)`, whose minus ends belong to `q` new streets with the chosen intervals. If each interval occurs `m` times before the layer, each new interval occurs `m/p` times after it. So all divisions are possible, and before each layer, for `d` odd before each second layer, there are `M` streets.

*Count.* For `d = 2K` each layer has `M/K` crossings with `K(K-1)/2` rises. For `d = 2K+1` a layer of type `(K, K+1)` has `M/K` crossings with `K(K+1)/2` rises, and the next layer has `(M(K+1)/K)/(K+1) = M/K` crossings with `K(K-1)/2` rises. So the mean number of rises at a crossing is `rho = K(K-1)/2` or `rho = K^2/2`, and

    rho/(d(d-1) - rho) = k/(7k+4):

for `d = 2K` this is `(K-1)/(4(2K-1) - (K-1)) = (K-1)/(7K-3)`, and for `d = 2K+1` it is `K/(4(2K+1) - K) = K/(7K+4)`.

*Closing up.* The `M` first streets have no minus end yet, and the `M` last ones no plus end. Take `d` copies of everything and put the `2dM` free ends in groups of `d` at `2M` new crossings, in any way. Now `G_d` acts on the set of all places. The new crossings have at most `d(d-1)` rises each, and there are `2M` of them, against at least `dNM/K` others. For `N -> infinity` the ratio of rises to falls tends to `k/(7k+4)`. So `kappa(G_d, P_d) <= k/(7k+4)`. QED

## Theorem 3

In `PSL_2(Z)` let `s` and `r` be the images of the matrices of the same name in `no-one-way-streets-for-sl2z`. Then `s^2 = r^3 = 1`, `PSL_2(Z)` is the free product of the groups generated by `s` and `r`, `u = s r` and `l = s^(-1) r^(-1) = s r^2`. So `kappa(PSL_2(Z), {u,l}) = 1/11`.

*Lower bound for `SL_2(Z)`.* Take an `eps`-action, and let `z = s^2`, which is central of order 2; relations with `z` hold for most `x`. Put `M(x) = max(h(x), h(zx))` and `m(x) = min(h(x), h(zx))`. Then `M(zx) = M(x)` and `m(zx) = m(x)` for most `x`. So `M(s^2 x) = M(x)` and `M(s^(-1)x) = M(sx)`, and the argument for all crossings in Theorem 2 applies to `M` and to `m` with `d = 3`, although `s` has order 4. Therefore

    falls(M) <= 11 rises(M) + C eps,        falls(m) <= 11 rises(m) + C eps.            (3)

Let `p` be `u` or `l`. For most `x` we have `pzx = zpx`. Compare the pair `(h(x), h(zx))` with the pair `(h(px), h(pzx))`. Let `R_x` and `F_x` be the numbers of rises and falls in the two comparisons `h(x), h(px)` and `h(zx), h(zpx)`, and let `R'_x` and `F'_x` be the numbers of rises and falls in the two comparisons `M(x), M(px)` and `m(x), m(px)`.

* `R'_x <= 2R_x`: if `R_x = 0`, then neither the maximum nor the minimum rises.
* `F_x <= F'_x + R_x`: if `R_x = 0` and `F_x = 1`, the sum of the two values falls, so the maximum or the minimum falls. If `R_x = 0` and `F_x = 2`, both fall. If `R_x = 1`, then `F_x <= 1`. If `R_x = 2`, then `F_x = 0`.

The sum over `p` and the mean over `x` of `R_x` is `2 rises(h)` up to `C eps`, the same for `F_x`, and for `R'_x` and `F'_x` it is `rises(M) + rises(m)` and `falls(M) + falls(m)`. With (3),

    2 falls(h) <= falls(M) + falls(m) + 2 rises(h) + C eps <= 11(rises(M) + rises(m)) + 2 rises(h) + C eps <= 46 rises(h) + C eps.

So `kappa(SL_2(Z), {u,l}) >= 1/23`.

*The number `1/23` is not reached.* Let `SL_2(Z)` act on a finite set, and let `falls(h) = 23 rises(h)`. All errors are 0, so all inequalities above are equalities: `falls(M) = 11 rises(M)`, `falls(m) = 11 rises(m)`, and `rises(M) + rises(m) = 4 rises(h)`. The argument in Theorem 2 that the number is not reached applies to `M` and to `m`: it uses the lemma at each `y`, and that the sums of `M(y) - M(sy)` and of its sign over all `y` are 0. The second holds because `M(s^2 y) = M(y)`. So `M` and `m` have no falls, hence no rises, hence `rises(h) = 0` and `falls(h) = 0`.

*Upper bound for `SL_2(Z)`.* We build finite sets with an action of `SL_2(Z)` whose ratio of rises to falls tends to `1/23`. The proof is due to the referee.

**(a) Actions.** `SL_2(Z)` is the amalgam of `<s>` and `<r, z>` over `z = s^2`. A *crossing* has six points `r^j y, z r^j y` and three places `{r^j y, z r^j y}`. A *street* is a cycle `y, sy, zy, s^(-1)y`, with the two ends `{y, zy}` and `{sy, s^(-1)y}`. Streets may join places in any way, and each end may be turned (`y` and `zy` exchanged). At a place write `(i, o, i', o')` for `h` at `y, sy, zy, s^(-1)y`. The 12 steps at a crossing go from `i_j` to `o_(j+1)` and `o'_(j-1)`, and from `i'_j` to `o'_(j+1)` and `o_(j-1)`.

**(b) Splitting.** A *falling street* has values `c1 < c2 < c3 < c4`, in the order `c4, c3, c2, c1` along `s`. Its upper end is `(c4, c3, c2, c1)`, its lower end is `(c1, c4, c3, c2)`, and each may be turned. Let `D, E, F` be falling streets with

    e1 < d1 < d2 < f1 < f2 < e2 < e3 < d3 < d4 < f3 < f4 < e4.

A crossing with the places `(d1,d4,d3,d2)`, `(e2,e1,e4,e3)`, `(f3,f2,f1,f4)` in this order has one rise, from `d1` to `f4`, and 11 falls. It has the upper end of `E` and the lower ends of `D` and `F`.

**(c) Absorbing.** Let `a` and `b` be streets with values `a1 < a2 < a3 < a4`, in the order `a1, a2, a4, a3` along `s`, the same for `b`, and let `C` be a falling street. A crossing with the places `(a1,a2,a4,a3)`, `(b3,b1,b2,b4)`, `(c4,c3,c2,c1)` has 12 falls if

    b1 < a1,  a2 < b2,  a3 < c2,  c3 < b3,  b4 < a4,  b4 < c4,  c3 < a4,  c1 < a1,  c1 < b2,  a2 < c4,  b1 < c2

(and then `a3 < b3`).

*Chains.* Let `q < p`, and let `c^1, ..., c^n` be falling streets with `c1 < q < c2 < c3 < p < c4` for each of them, whose *middles* `[c2, c3]` are pairwise disjoint. Number them from the highest middle to the lowest. For small `eta > 0` and `t = 0, ..., n` let `a^t` be the street with `a1 = q + t eta`, `a2 = q + (2n+1-t) eta`, `a4 = p + t eta`, and `a3` between the middles of `c^(t+1)` and `c^t` (for `t = 0` between the first middle and `p`, for `t = n` between `q + (2n+2) eta` and the last middle). Then `a^t`, `a^(t-1)`, `c^t` satisfy the conditions of (c). So `n` crossings without a rise absorb the `n` upper ends, and two ends of the chain stay free.

**(d) Trees.** Let `L >= 2`, and let `q_1 < ... < q_L < x < p_1 < ... < p_L` have distances at least 1. Put `q_(L+1) = p_0 = x` and `delta = 1/(8L)`. The *leaf* number `i` is the falling street with the values

    (q_i - delta, q_(i+1) - 2 delta, p_(i-1) + 2 delta, p_i + delta).

Let `N_L` be leaf `L`, and for `i < L` let `N_i` be the falling street with the values

    (q_i - 3delta/2, x - delta - i delta/(2L), p_(i-1) + 3delta/2, p_L + (2L+1-i) delta).

Then `D` = leaf `i`, `E = N_i`, `F = N_(i+1)` satisfy (b) for `i = 1, ..., L-1`. So `L-1` splittings lead from `N_1` to the `L` leaves. Leaf `i` fits into a chain with `(q, p) = (q_i, p_i)`, and its middle is `M_i = [q_(i+1), p_(i-1)]` up to `2 delta < 1/4` at each end.

**(e) Many trees with long chains.** Let `B = L + 1`. For integers `x` and `0 <= a_1 < a_2 < ... < a_(L-1)` take the tree with

    p_i = x + i B^(a_1)  (1 <= i <= L-1),   q_L = x - B^(a_1),   q_i = p_i - B^(a_(L+1-i))  (2 <= i <= L-1),   q_1 = -W,   p_L = W,

`W` very large. The order is right because `L B^(a_1) < B^(a_2)`. Now

    M_i = [p_i + B^(a_1) - B^(a_(L-i)), p_i - B^(a_1)]    for i <= L-2,
    M_(L-1) = [p_(L-1) - L B^(a_1), p_(L-1) - B^(a_1)],        M_L = [q_L + B^(a_1), q_L + L B^(a_1)]

(for `L = 2` only the last two lines). Fix `i <= L-1` and put `j = L - i`. Consider the trees with the same `p_i`, the same `a_m` for `m > j`, and the same differences `a_m - a_1` for `m <= j`. They have the same `q_i`. Among them take those with `a_1` in one residue class modulo `a_j - a_1 + 1`. For two of these trees, with `a_1 < a'_1`, we have `a'_1 > a_j`, so the upper end `p_i - B^(a'_1)` of `M'_i` is below the lower end of `M_i`. All `M_i` lie inside `(q_i, p_i)`. So one chain absorbs the leaves number `i` of all these trees. For `i = L` take the trees with the same `q_L` and the same `a_m`, `m >= 2`, and any `a_1`. Their middles are disjoint, because `L B^(a_1) < B^(a_1 + 1)`.

Let `a_(m+1) - a_m` run over `1, ..., g_m` for `m <= L-2`, let `a_(L-1)` run over an interval of `g_(L-1)` integers above `g_1 + ... + g_(L-2)`, and let `x` run over `1, ..., N`. If `g_1` is large, `g_(m+1)` is large compared with `g_1 + ... + g_m`, and `N` is large compared with all powers `B^(a_m)`, then the mean length of the chains of each kind is as large as we like: for `i <= L-1` the number of these chains is at most `(N + L B^A) (1 + g_1 + ... + g_(j-1))/g_j` times the number of choices of `a`, where `A` is the largest value of `a_(L-1)`, and for `i = L` the same with `j = 1`. The number `W` is chosen after `N` and is the same for all trees.

**(f) Count.** Let there be `T` trees and `C` chains. There are `(L-1)T` splittings with 1 rise and 11 falls, and `LT` absorbing crossings with 12 falls. Free are `T` lower ends of the streets `N_1` and `2C` ends of chains. Take three copies and put the free ends in groups of three at `T + 2C` new crossings, in any way. These have at most 12 rises each. So

    kappa(SL_2(Z), {u,l}) <= rises/falls <= [ (L-1) + 4 + 8C/T ] / [ 11(L-1) + 12L ].

Let `C/T -> 0`, then `L -> infinity`. The limit is `1/23`. QED

*Checks by computer.* `closed_example.py`, by the second reader, builds closed sets from the family in (e) for `L = 2, 3, 4`, with up to 167760 points. `ref_sl2_gluing.py` builds a variant of the case `L = 2`, with other trees than in (e), as a set of 57084 points with explicit permutations, checks the relations of `SL_2(Z)`, and counts all steps: each splitting has 1 rise and 11 falls, each absorbing crossing has 12 falls. `ref_sl2_design.py` evaluates trees and chains in exact arithmetic for `L = 2, 3, 4` and at random for `L = 5, 8, 12`. Convergence is slow. The smallest bound evaluated in this way is `1/11.90`, for `L = 3`, with all three leaves starting at one crossing with 3 rises. The limit `1/23` rests on the proof, not on a computation.

## Corollary

For `i != j` the moves `e_ij(1)` and `e_ji(1)` are the two shears of a copy of `SL_2(Z)` in `SL_n(Z)`. Add the inequalities `rises >= falls/23 - eta` for all these pairs. For the second part let `n >= 2` and consider an `eps`-action of `SL_(n+1)(Z)`. For each of the `n + 1` coordinates, the moves that do not use it are the moves of a copy of `SL_n(Z)`. Add the `n + 1` inequalities for these copies. Each move is counted `n - 1` times, so the error `eta` becomes `eta (n+1)/(n-1)`. For a given `eta` we take `eps` so small that the relations needed for all `n + 1` copies are among those that nearly hold. So `kappa(SL_(n+1)(Z)) >= kappa(SL_n(Z))`. QED
