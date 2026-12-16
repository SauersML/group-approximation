---
rg: 2
id: non-sofic-groups-expand-over-sofic-stabilizers-proof
kind: route
title: "Put a finite world for the sofic stabilizer over each point of a finite piece of the coset space; for hyperbolic groups use a free normal subgroup and growth tightness"
target: non-sofic-groups-expand-over-sofic-stabilizers
requires: [finite-worlds-fool-nearly-all-or-exponentially-few]
---

We use the words of [the statement](non-sofic-groups-expand-over-sofic-stabilizers.md) and of [the page on fooled points](finite-worlds-fool-nearly-all-or-exponentially-few.md). A *world* for `(G,S)` is a finite set `Z`, not empty, with one permutation for each `s` in `S`. A point `z` is *`r`-right* if for all words `u`, `v` of length at most `r` in the letters `s` and `s^(-1)` we have `u z = v z` exactly if `u = v` in `G`. The supremum of the shares of `r`-right points is `a(r)`. Groups act from the left, and a word is applied letter by letter from right to left.

## 1. Floors over a piece

**Lemma 1.** *Let `H` be a sofic subgroup of `G`, and `Q` a finite subset of `G/H`, not empty. Then `a(r) >= |Q| / |B_r Q|`.*

*Proof.* Let `P = B_r Q`. For each `q` in `G/H` choose an element `t(q)` of `G` with `t(q) H = q`. For `g` in `G` and `q` in `G/H` let

    c(g,q) = t(gq)^(-1) g t(q).

This is an element of `H`, since `g t(q) H = gq = t(gq) H`. We have

    c(gh, q) = c(g, hq) c(h, q),        c(s^(-1), sq) = c(s, q)^(-1).        (1)

Let `E` be the finite set of all `c(s,q)` with `s` in `S` and `q`, `sq` in `P`, and let `H'` be the subgroup of `H` that it generates. `H'` is sofic. Let `eps > 0`. There is a world `Z` for `(H',E)` in which all but the share `eps` of the points are `r`-right. (If `E` is empty, let `Z` be one point.)

On `P x Z` let `s` in `S` act by

    s (q, z) = (sq, c(s,q) z)        if q and sq are in P.

This is a bijection from `{q : q, sq in P} x Z` to `{q : q, s^(-1)q in P} x Z`. What is left out on both sides has the same number of points. So we can extend it to a permutation of `P x Z`. By (1) a letter `s^(-1)` acts by the same formula, `s^(-1) (q,z) = (s^(-1)q, c(s^(-1),q) z)`, if `q` and `s^(-1)q` are in `P`.

Let `q` be in `Q`, and let `z` be `r`-right in `Z`. We show that `(q,z)` is `r`-right for `(G,S)`. Let `u = u_k ... u_1` be a word of length `k <= r`. All points `u_i ... u_1 q` are in `B_r Q = P`. So no step uses the part of the permutations that we chose freely, and

    u (q,z) = (uq, u' z),

where `u'` is the word `c(u_k, u_(k-1) ... u_1 q) ... c(u_1, q)` of length `k` in the letters `E` and their inverses. By (1) this word stands for the element `c(u,q)`. Let `v` be another word of length at most `r`. Then `u (q,z) = v (q,z)` says that `uq = vq` and `u' z = v' z`. Since `z` is `r`-right for `(H',E)`, the second equation says `c(u,q) = c(v,q)`. If `uq = vq`, this is `t(uq)^(-1) u t(q) = t(uq)^(-1) v t(q)`, that is, `u = v` in `G`. On the other side `u = v` in `G` gives `uq = vq` and `c(u,q) = c(v,q)`. So `(q,z)` is `r`-right.

Hence `a(r) >= (1 - eps) |Q| / |P|` for every `eps > 0`. QED

## 2. Theorem 1

Let `G` act on `X` with sofic stabilizers, and let `Q` be a finite subset. Each orbit is, as a set with an action, `G/H` for a stabilizer `H`. `Q` is the disjoint union of its parts `Q_i` in finitely many orbits, and `B_r Q` is the disjoint union of the sets `B_r Q_i`. By Lemma 1 `|B_r Q_i| >= |Q_i| / a(r)` if `Q_i` is not empty. The sum over `i` is the inequality of the theorem.

*Growth.* Let `G` be not sofic. For one point, `Q = {x}`, the inequality says `|B_n x| >= 1/a(n)` for all `n`. Let `c < rate(G,S)`. Since `- log a(n) / n` tends to the rate, there is a number `n_0`, which depends only on `G`, `S` and `c`, such that `1/a(n) >= e^(cn)` for all `n >= n_0`.

If `H` is a subgroup, apply this to `X = G/H`; the stabilizers are the conjugates of `H`. If `N` is normal, then `B_n N/N` is the ball of radius `n` in `G/N`.

*Spectral gap.* Let `t` be the smallest number with `a(t) < 1`, and `d = 1/a(t) - 1 > 0`. Let `m` be the number of the letters of `S`, their inverses and 1, counted with repetition. For a finite subset `Q` of `X`, not empty, `B_t Q` has at least `d|Q|` points outside `Q`. For each such point `y` choose a letter by letter path of at most `t` steps from a point of `Q` to `y`, and take the first step that leaves `Q`. It is a pair (point `q` of `Q`, letter `s`) with `sq` not in `Q`. From one such pair at most `m^(t-1)` points `y` can come: `y` is reached from `sq` by at most `t - 1` letters, and we fill up with the letter 1. So there are at least `e|Q|` such pairs, with `e = d / m^(t-1)`, which depends only on `G` and `S`.

`M` is self-adjoint. Let `f >= 0` have finite support and `l^2`-norm 1. Then

    <f, f> - <M f, f> = (1/2m) sum over letters s and points x of (f(sx) - f(x))^2.

By Cauchy and Schwarz

    sum |f(sx)^2 - f(x)^2| <= (sum (f(sx) - f(x))^2)^(1/2) (sum (f(sx) + f(x))^2)^(1/2) <= (sum (f(sx) - f(x))^2)^(1/2) (4m)^(1/2).

On the other side `f^2` is an integral over `h > 0` of the indicator functions of the sets `Q_h = {f^2 > h}`, and for each of them the sum of `|1(sx) - 1(x)|` over all letters and points is at least `2e|Q_h|` (pairs that leave `Q_h`, and, with the inverse letters, pairs that enter it). So the left side is at least `2e`. Hence `sum (f(sx) - f(x))^2 >= e^2/m` and `<M f, f> <= 1 - e^2/(2m^2)`. For a general real or complex `f` we have `|<M f, f>| <= <M |f|, |f|>`, since `M` has nonnegative entries. So `||M|| <= 1 - e^2/(2m^2)`.

*The converse.* If `G` is sofic, let it act on one point. The stabilizer is `G`, `|B_n x| = 1`, and `||M|| = 1`. QED

## 3. Theorem 2

*The rate is smaller than the growth.* Let `G` be hyperbolic and not virtually cyclic. We use two theorems.

- (Delzant; Dahmani--Guirardel--Osin.) For an element `g` of infinite order there is a number `n >= 1` such that the normal subgroup generated by `g^n` is free.
- (Arzhantseva--Lysenok.) If `N` is an infinite normal subgroup of `G`, then `w(G/N, S) < w(G,S)` for every finite generating set `S`.

`G` is infinite, so it has an element `g` of infinite order. Let `N` be the normal subgroup generated by `g^n`. It is free and infinite. Free groups are residually finite, so `N` is sofic. By part 1 of Theorem 1 `rate(G,S) <= w(G/N,S)`; if the rate is 0, this is clear. Hence `rate(G,S) <= w(G/N,S) < w(G,S)`.

*Pieces are not better than balls.* Hyperbolic groups have the property of rapid decay (Jolissaint; de la Harpe): there are `C_1`, `D_1` such that for every function `f` on `G` with support in `B_r` the operator "convolution with `f`" on `l^2(G)` has norm at most `C_1 (1+r)^(D_1) ||f||_2`. Let `P` be a finite piece of `G` and `Q = {p in P : B_r p in P}`, not empty. The function `1_(B_r) * 1_Q` lives on `B_r Q`, which is contained in `P`, and the sum of its values is `|B_r| |Q|`. So

    |B_r| |Q| <= |P|^(1/2) ||1_(B_r) * 1_Q||_2 <= |P|^(1/2) C_1 (1+r)^(D_1) |B_r|^(1/2) |Q|^(1/2).

This says `|P|/|Q| >= |B_r| / (C_1^2 (1+r)^(2 D_1))`. So `1/b(r) >= |B_r| / (C (1+r)^D)` with `C = C_1^2` and `D = 2 D_1`, and `liminf - log b(r) / r >= w(G,S)`. On the other side the piece `P = B_r` with the point 1 gives `b(r) >= 1/|B_r|`, so `limsup - log b(r) / r <= w(G,S)`. QED

*Remark.* For free groups with free generators one has `1/b(r) = (2k-1)^r` for `k >= 2` generators, while the rate is 0: for each finite `Q` the set `B_1 Q` has at least `(2k-1)|Q|` points, and large balls show that no larger number is possible. The gap in Theorem 2 has the same origin: the worlds of Lemma 1 are not pieces of `G`. They are coverings, in a loose sense, of pieces of a quotient.
