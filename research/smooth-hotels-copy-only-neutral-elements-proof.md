---
rg: 2
id: smooth-hotels-copy-only-neutral-elements-proof
kind: route
title: "Fixed points with a given derivative are finite in number and are fixed by everything that commutes; Pliss's lemma; translation numbers of Heisenberg relations"
target: smooth-hotels-copy-only-neutral-elements
requires: []
---

The notation is that of the claim. `Diff` is the group of orientation-preserving C^1 diffeomorphisms of `[0,1]`.

## Proof of Theorem A

For `k in N` let `F_k` be the set of all fixed points of `a_k` with derivative `l`, and `F_oo` the same for `a_oo`.

*These sets are finite.* `F_k` is closed, because `a_k` and its derivative are continuous. If it were infinite, it would contain a point `z` that is a limit of other points of `F_k`. The difference quotients of `a_k` at `z` along these fixed points are 1, so `a_k'(z) = 1`, and not `l`. The same holds for `F_oo`.

*What commutes with `a_k` fixes every point of `F_k`.* Let `g` in `Diff` commute with `a_k`. If `y` is in `F_k`, then `a_k(gy) = gy`, and by the chain rule the derivative of `a_k = g a_k g^-1` at `gy` is that of `a_k` at `y`. So `g` permutes the finite set `F_k`. As `g` is increasing, it fixes each of its points.

*`F_k` is contained in `F_oo`.* Let `r(b) = b_oo b_k^-1`. This element commutes with `P_k`, so for `b, b'` in `P`

    (bb')_oo = r(b) b_k r(b') b'_k = r(b) r(b') (bb')_k,

and `r` is a homomorphism. All `r(b)` commute with `a_k`, so they fix each `y` in `F_k`. By the chain rule `b -> r(b)'(y)` is a homomorphism from `P` to the positive real numbers. It is trivial on `[P,P]`, so `r(a)'(y) = 1`. Therefore `a_oo = r(a) a_k` fixes `y`, with derivative `1 * l = l`.

*`F_j` and `F_k` are disjoint for `j != k`.* All `b_j` commute with `a_k`, so they fix each `y` in `F_k`, and `b -> b_j'(y)` is a homomorphism from `P` to the positive real numbers. So `a_j'(y) = 1`, and `y` is not in `F_j`.

So the sets `F_k` are pairwise disjoint subsets of the finite set `F_oo`, and at most as many of them are not empty as `F_oo` has points. QED

*Proof of the corollary.* Apply Theorem A to the homomorphisms `b -> phi(b_k)` and `b -> phi(b_oo)`; the hypotheses are (H4). By (H0) `a` is in `[P,P]`. By (H3) `a_k = p_k sigma^-1 a sigma p_k^-1`. So if `phi(a)` has a fixed point with derivative `l != 1`, then all `phi(a_k)` have one. There are infinitely many `k`, which contradicts Theorem A. QED

## Proof of Theorem B

`D_(m+n) <= D_m + D_n`, by the chain rule. So `D_n / n` tends to `d = inf D_n / n`. Suppose that `d > 0`. We find an element of `H` with a fixed point at which its derivative is less than 1.

*A contracting word.* Let `L` be the maximum of `|log s'(x)|` over `s in S` and `x`. Then `L > 0`. For every `n` there are a product `w` of `n` elements of `S` and a point `x` with `|log w'(x)| >= dn`. If `log w'(x)` is positive, we replace `w` by `w^-1` and `x` by `wx`. So let `w = s_n ... s_1`, `x_0 = x`, `x_i = s_i(x_(i-1))`, `a_i = log s_i'(x_(i-1))`, and `a_1 + ... + a_n <= -dn`.

*Good times (Pliss's lemma).* Call `i` in `{0, ..., n-1}` *good* if `a_(i+1) + ... + a_j <= -(d/2)(j-i)` for all `j` with `i < j <= n`. There are at least `dn/(2L)` good `i`. For the proof let `T_i` be the sum of `a_m + d/2` over `1 <= m <= i`, and `M_i` the maximum of `T_i, ..., T_n`. So `i` is good exactly if `T_i >= T_j` for all `j > i`, that is, if `M_i = T_i`. We have `M_0 >= T_0 = 0` and `M_n = T_n <= -dn/2`. If `i` is not good, then `M_i = M_(i+1)`. If `i` is good, then `M_i - M_(i+1) <= T_i - T_(i+1) = -a_(i+1) - d/2 <= L`. So `dn/2 <= M_0 - M_n <= L * (number of good i)`.

*A neighbourhood is contracted.* Choose `r > 0` such that `|log s'(x) - log s'(y)| <= d/4` for all `s in S` and all `x, y` with `|x - y| <= r`. Let `i` be good and `I_i` the interval of all `y` in `[0,1]` with `|y - x_i| <= r`. Then for `i <= j <= n` the derivative of `s_j ... s_(i+1)` on `I_i` is at most `exp(-(d/4)(j-i))`. This is clear for `j = i`. If it holds for all numbers from `i` to `j`, then the images of a point `y` of `I_i` under `s_m ... s_(i+1)`, `i <= m <= j`, have distance at most `r` from `x_m`. So the logarithm of the derivative of `s_(j+1) ... s_(i+1)` at `y` is at most `a_(i+1) + ... + a_(j+1) + (d/4)(j+1-i) <= -(d/4)(j+1-i)`.

*A return.* Divide `[0,1]` into `K` intervals of length at most `r/4`, and choose `m` with `exp(-dm/4) <= 1/4`. If `n` is large, there are more than `Km` good times. So for some two good times `i < j` with `j - i >= m` the points `x_i` and `x_j` lie in the same small interval. Let `u = s_j ... s_(i+1)`. For `y` in `I_i` the distance of `uy` from `x_j` is at most `r/4`, and that of `x_j` from `x_i` is at most `r/4`. So `u` maps `I_i` into itself, and it has a fixed point in `I_i`. There its derivative is at most 1/4. If this fixed point is 0 or 1, the derivative is one-sided. This proves that `D_n / n -> 0` if all fixed points are neutral.

*1.* By the mean value theorem each `wI` has length at least `exp(-D_n)|I|`. The different ones are disjoint and lie in `[0,1]`.

*2.* Let `J` be the open interval between `f(I)` and `g(I)`. It is not empty, because these two closed intervals are disjoint, and it is contained in the interval `I`. For two different products `w, w'` of elements `f, g` (without inverses) `wJ` and `w'J` are disjoint: if `w' = wv` with `v` not empty, then `vJ` is contained in `f(I)` or `g(I)`, so it is disjoint from `J`; and if `w = pfv` and `w' = pgv'`, then `wJ` is contained in `pf(I)` and `w'J` in `pg(I)`. So for every `n` one of the `2^n` products of length `n` maps `J` to an interval of length at most `2^-n`, and its derivative is at most `2^-n/|J|` at some point. If `f` and `g` are products of `q` elements of `S`, then `D_(qn) >= n log 2 + log |J|`, and `D_n / n` does not tend to 0.

*3.* Let `b != 1`. Take `y` with `by != y`; we may assume `by > y`, otherwise we replace `b` by `b^-1`. Let `I` be the open interval from `y` to `by`. The intervals `b^i I`, `0 <= i < M`, are disjoint, so one of them has length at most `1/M`. If `b^i` is a product of at most `C log i` elements of `S` for every `i >= 2`, then for large `M` all these `b^i` are products of at most `C log M` elements, and `D_m >= log M + log |I|` for `m` the integer part of `C log M`, and `D_n / n` does not tend to 0. In `BS(1,n)` let `0 <= i < n^k`, and let `c_0, ..., c_(k-1)` be the digits of `i` in base `n`. Then

    b^i = b^(c_0) a b^(c_1) a ... a b^(c_(k-1)) a^-(k-1),

a word of length at most `(n+1)k` in `a, b` and their inverses, which are fixed products of elements of `S`; and for `n^(k-1) <= i < n^k` this is at most a constant times `log i`, if `i >= 2`. QED

## Proof of Theorem C

*Two zooms.* By (H1) `sigma a_o sigma^-1 = a` and `sigma a sigma^-1 = a_o` for `a` in `A`. By (H3) `p_k a_o p_k^-1 = a_k`, and `p_j` commutes with `A_k` for `j != k`. So for `a` in `A`

    u a_o u^-1 = sigma p_1^-1 a_2 p_1 sigma^-1 = (a_2)_o,          v a_o v^-1 = (a_3)_o,                        (i)
    u^-1 v a_o v^-1 u = p_2^-1 p_3 a_o p_3^-1 p_2 = a_3,           v^-1 u a_o u^-1 v = a_2,                      (ii)
    u^-1 a u = p_2^-1 p_1 a_o p_1^-1 p_2 = p_2^-1 a_1 p_2 = a_1,   v^-1 a v = a_1.                               (iii)

By (i) conjugation by `u` and by `v` takes `A_o` into `A_o`; by (iii) conjugation by `u^-1` and by `v^-1` takes `A` into `A`; by (ii) conjugation by `u^-1 v` and by `v^-1 u` takes `A_o` into `A`.

Let `w` and `w'` be two different words of the same length in `u` and `v` (no inverses). Then *conjugation by `w^-1 w'` takes `A_o` into `A`.* For, let `p` be the longest common beginning. Then `w = p g s` and `w' = p g' s'` with `{g,g'} = {u,v}`, and `w^-1 w' = s^-1 (g^-1 g') s'`. Use (i) for `s'`, then (ii), then (iii) for `s^-1`.

*Many switches.* Fix `l`, let `n = 2^l`, and for each of the `n` words `w` of length `l` in `u, v` let `z_w = w z_o w^-1` and `x_w = w x w^-1`. As `z_o x = c x z_o` and `c` is central, `z_w x_w = c x_w z_w`. If `w != w'`, then `w^-1 z_(w') w` is in `A`, so by (H2) it commutes with `x` and with `z_o`. Hence `z_(w')` commutes with `x_w` and with `z_w`.

Put the words in alphabetical order. For integer vectors `d, e` whose entries are indexed by the words let `z^d` be the product of the `z_w^(d_w)` and `x^e` the product of the `x_w^(e_w)`, in this order. Then

    z^d x^e = c^(<d,e>) x^e z^d,        <d,e> = the sum of all d_w e_w.        (1)

*Short words.* If all entries of `e` are 0 or 1, then `z^e` and `x^e` are products of at most `5n` elements of `S`. For, the `w` are the ends of a binary tree of depth `l`, and in the product `w_1 z_o^(e_1) w_1^-1 w_2 z_o^(e_2) w_2^-1 ...` the piece `w_i^-1 w_(i+1)` is the way from one end to the next one. The whole way goes through each edge of the tree twice, and the tree has `2n - 2` edges. So there are at most `4n` letters `u, v, u^-1, v^-1`, and `n` letters `z_o`, or `x`.

*Blocks.* For a point `q'` with `cq' != q'` let the *block* of `q'` be the set of all points between two points of the orbit of `q'` under the powers of `c`. As `c` preserves the order, two blocks are equal or disjoint, and as `c` is central, `G` permutes the blocks. Let `K` be the block of `q`. If `g` in `G` commutes with `c` and `gK = K`, let `tau_K(g)` be the limit of `s_m / m`, where `s_m` is the integer with `c^(s_m) q <= g^m q < c^(s_m + 1) q` (if `cq > q`; otherwise with the inequalities reversed). This is the usual translation number. It exists, because `s_m + s_n <= s_(m+n) <= s_m + s_n + 1`. It does not depend on the choice of `q` in `K`, `tau_K(gc^i) = tau_K(g) + i`, and `tau_(hK)(hgh^-1) = tau_K(g)` for all `h` in `G`.

*Counting.* Let `D` be the group of all `d` in `Z^n` (entries indexed by the `n` words) with `z^d K = K`, and `r` the rank of `Z^n / D`. Choose `r` of the `n` unit vectors that are linearly independent modulo `D` over the rational numbers. For the `2^r` vectors `e` with entries 0 or 1 that vanish outside these places the blocks `z^e K` are different, because no difference of two such vectors is in `D`. So the points `z^e q` are different.

Let `d` be in `D` and `e` in `{0,1}^n`. By (1) `z^d = x^e (z^d c^(<d,e>)) (x^e)^-1`. So `z^d` maps the block `x^e K` to itself, with translation number `tau_K(z^d) + <d,e>`. If `x^e K = x^(e') K`, then `<d,e> = <d,e'>` for all `d` in `D`. As `D` has rank `n - r`, the vectors `e'` with this property lie in an affine subspace of dimension `r`, and such a subspace contains at most `2^r` vectors with entries 0 or 1. So among the points `x^e q` at least `2^(n-r)` are different.

One of the numbers `2^r` and `2^(n-r)` is at least `2^(n/2)`. All points used have the form `gq` with `g` a product of `5n` elements of `S`, where `n = 2^l`. For given `m >= 5` choose `l` with `5n <= m < 10n`. Then `n/2 > m/20`. QED

## Proof of Corollary D

Let `q` be a point of `[0,1]` that `phi(c)` moves, and `K` its block, an open interval. In the proof of Theorem C the blocks are counted: for `n = 2^l` at least `2^(n/2)` different blocks have the form `gK`, `g` a product of `5n` elements of `S`. Any two blocks are equal or disjoint. If all fixed points of all elements of the group generated by `phi(S)` were neutral, this would contradict the first consequence of Theorem B, applied to the finite set of all elements of `phi(S)` and their inverses. QED
