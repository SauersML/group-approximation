---
rg: 2
id: independent-switches-exclude-hoelder-derivatives-proof
kind: route
title: "Choose n of the 2n maps such that a block remembers how often each was used; then some random path has small blocks, and the distortion argument of Kopell's lemma applies"
target: independent-switches-exclude-hoelder-derivatives
requires: [nonhyperlinear-by-copies-of-a-perfect-group, smooth-hotels-copy-only-neutral-elements]
---

## Proof of Theorem G

Suppose `c != 1`. As `a <= 1`, we have `n >= 2`. We may assume `a < 1` (the exponent `1/(1-a)` occurs below), because `a` can be made smaller as long as `a > 1/n`.

*`c` has a fixed point.* On `[0,1]` this is clear. On the circle, the rotation number is a homomorphism on every commutative group of orientation-preserving homeomorphisms, and it does not change under conjugation. As `z_1 x_1 z_1^-1 = c x_1`, the rotation numbers of `x_1` and `c x_1` are equal, so the rotation number of `c` is 0.

*Blocks.* A *block* is a connected component of the set of all points that `c` moves. It is an open interval or arc `K`, `c` fixes its ends (on the circle the two ends can be the same point), and has no fixed point in `K`. All maps that commute with `c` permute the blocks, and different blocks are disjoint. If `g` commutes with `c` and `gK = K`, let `tau_K(g)` be the translation number of `g` on `K` with respect to `c`: the limit of `s_m/m`, where `s_m` is the integer such that `g^m q` lies in the part of `K` from `c^(s_m) q` to `c^(s_m + 1) q`, the first point included. It exists and does not depend on the point `q` of `K`; `tau_K(gc^i) = tau_K(g) + i`; and `tau_(fK)(fgf^-1) = tau_K(g)` if `f` commutes with `c`.

Fix a block `K`. For `v` in `Z^n` let `z^v` be the product of the `z_i^(v_i)`. For a product `w` of some of the maps `x_1, ..., x_n`, in any order and with repetitions, let `e(w)` in `Z^n` count how often each `x_i` occurs. Then

    z^v w = c^(<v,e(w)>) w z^v,        <v,e> = v_1 e_1 + ... + v_n e_n.        (1)

Let `D` be the group of all `v` in `Z^n` with `z^v K = K`.

*The choice of `n` maps.* Choose a set `R` of indices such that the unit vectors with index in `R`, together with a basis of `D`, form a basis of the rational vector space `Q^n`. Let `I` be the set of the other indices. Then:

- (I) If `v` is in `D` and vanishes outside `R`, then `v = 0`.
- (II) If `f` in `Z^n` vanishes on `R`, and `<v,f> = 0` for all `v` in `D`, then `f = 0`. For then `<v,f> = 0` for all `v` in `Q^n`.

We use the `n` maps `z_i` with `i` in `R` and `x_i` with `i` in `I`. Each of these `z_i` commutes with each of these `x_j`, as `i != j`. So every product of these maps has the form `z^e w`, where `e` in `N^n` vanishes outside `R`, and `w` is a word in the `x_i`, `i` in `I`, whose count `f = e(w)` vanishes on `R`. The *level* of `(w,e)` is the number of factors, the sum of all entries of `e` and `f`.

*Let `J` be a block. All pairs `(w,e)` with `z^e w K = J` have the same count `f = e(w)`, and for every word `w` there is at most one such `e`.* Let `v` be in `D`. By (1) `(z^e w)^-1 z^v (z^e w) = w^-1 z^v w = c^(<v,f>) z^v`. So `z^v` maps `J` to itself, with translation number `tau_J(z^v) = tau_K(z^v) + <v,f>`. So `J` determines `<v,f>` for all `v` in `D`, and by (II) it determines `f`. If `z^e w K = z^(e') w K`, then by (1) `z^(e-e') K = K`, as `cK = K`. So `e - e'` is in `D`, and `e = e'` by (I).

*A path with small blocks.* We go from `K` step by step: `K_0 = K` and `K_(m+1) = g K_m`, where `g` is one of the `n` maps, chosen at random: if after `m` steps a map has been used `s` times, it is chosen with probability `(s + 1)/(m + n)`. (These probabilities add up to 1.) A given sequence of `m` choices in which the maps occur `s_1, ..., s_n` times has the probability

    s_1! ... s_n! / ( n (n+1) ... (n+m-1) ).

Let `(w,e)` be a pair of level `m`, and let `w` have `k` letters with count `f`. Write `e!` for the product of all `e_i!`, and `f!` in the same way. There are `m!/(k! e!)` sequences of `m` choices that lead to `(w,e)`. So the probability of `(w,e)` after `m` steps is

    [ m!/(k! e!) ] e! f! / ( n (n+1) ... (n+m-1) ) = (f!/k!) / N_m,        N_m = binomial(m+n-1, n-1).

Let `J` be a block, and let `f` be the count that belongs to it, with sum `k`. There are `k!/f!` words with this count. For each such word `w` there is at most one `e` with `z^e w K = J`, and then the level is `k` plus the sum of `e`. So each word leads to `J` at one level at most. So

    the sum over all m >= 0 of N_m P(K_m = J) is at most (k!/f!)(f!/k!) = 1.

Multiply by `|J|` and add over all blocks. The blocks are disjoint, so (if we give the circle the length 1) with `E_m`, the expected value of `|K_m|`,

    sum_m N_m E_m <= sum_J |J| <= 1.

The expected value of `|K_m|^a` is at most `E_m^a`. By Hölder's inequality

    sum_m E_m^a = sum_m (N_m E_m)^a N_m^(-a)  <=  (sum_m N_m E_m)^a (sum_m N_m^(-a/(1-a)))^(1-a).

`N_m` is at least a constant times `m^(n-1)`, for `m >= 1`, and `(n-1) a/(1-a) > 1` because `an > 1`. So the right side is finite, and the expected value of the sum of all `|K_m|^a` is finite. Hence there is one infinite path for which the sum of all `|K_m|^a` is finite. Fix it, and let `w_m` be the product of the first `m` maps, `w_m K = K_m`.

*Bounded distortion.* The functions `log g'`, for the `n` maps `g`, satisfy a Hölder condition with exponent `a` and a common constant `C`. So for `y, z` in `K`

    |log w_m'(y) - log w_m'(z)| <= sum_j C |K_j|^a <= C',        C' independent of m, y, z.

*The contradiction (as in Kopell's lemma).* Let `k` be an integer and `y` in `K`. As `c^k = w_m^-1 c^k w_m`,

    (c^k)'(y) = [ w_m'(y) / w_m'(c^k y) ] (c^k)'(w_m y).

The first factor lies between `exp(-C')` and `exp(C')`. The second factor tends to 1 for `m -> infinity`: `c^k` maps `K_m` to itself, so its derivative is 1 at some point of the closure of `K_m`, by the mean value theorem; the length of `K_m` tends to 0; and `(c^k)'` is uniformly continuous. So `(c^k)' >= exp(-C')` on `K` for every integer `k`. Let `T` be the interval from a point `y` of `K` to `cy`. Then `|c^k T| >= exp(-C') |T| > 0` for all `k >= 0`. But these intervals are disjoint up to their ends, and all of them lie in `K`. This is a contradiction. QED

## Proof of the corollary

Let `u = sigma p_1^-1 p_2` and `v = sigma p_1^-1 p_3`. The proof of Theorem C in `smooth-hotels-copy-only-neutral-elements-proof` ("Many switches") shows the following for every `l`. For the `2^l` words `w` of length `l` in the letters `u, v` let `z_w = w z_o w^-1` and `x_w = w x w^-1`. Then `z_w x_w = c x_w z_w`, and for `w != w'` the element `z_(w')` commutes with `x_w` and with `z_w`. All these maps commute with `c`. So Theorem G applies with `n = 2^l`. Choose `l` with `2^l > 1/a`. QED
