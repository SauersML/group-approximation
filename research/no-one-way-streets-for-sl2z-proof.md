---
rg: 2
id: no-one-way-streets-for-sl2z-proof
kind: route
title: "Compare a place with its image under the quarter turn: the comparison changes sign under a move of order 4 and may not be positive twice in a row under a move of order 3"
target: no-one-way-streets-for-sl2z
requires: []
---

`C` is a universal constant that may change from line to line. "Most `x`" means: outside a set of weight at most `C eps`. A bijection that is a word of bounded length in `u, l` changes `mu` by at most `C eps`, so the preimage of a set of weight `C eps` has weight `C eps`. So finitely many relations and inequalities that hold for most `x` also hold for most `x` at all images of `x` under finitely many fixed words. In particular `s^4 = 1`, `r^3 = 1`, `z r = r z`, `z s = s z = s^(-1)`, `u = s r` and `l = s^(-1) r^(-1)` hold at most `x`.

## Step 1. A sign that flips cannot be negative twice in a row

**Lemma 1.** Let `S : X -> [-1, 1]` satisfy `S(sx) = -S(x)` for most `x` and `S(x) + S(rx) <= C eps` for most `x`. Then the average of `|S|` is at most `C eps`.

*Proof.* `s` almost preserves the weight, so the average of `S` is within `C eps` of its negative, and it is at most `C eps` in absolute value. So the average of `S + S∘r` is at most `C eps` in absolute value. This function is at most `C eps` at most places, so the average of its absolute value is at most `C eps`. Hence, up to errors with average `C eps`,

    S = - S∘r = S∘r^2 = - S∘r^3 = - S.                                                QED

Three is odd: this is the whole point.

## Step 2. The function `S`

`Phi` is bilinear, `Phi(P, Q) = - Phi(Q, P)`, and `P <=_eps Q` implies `Phi(P, R) <= Phi(Q, R) + 2 eps` for all `R`, because

    Phi(P, R) = sum_j R(j) [ P(p > j) + P(p > j-1) - 1 ].                              (1)

From `u = s r` and `nu_(ux) <=_eps nu_x` with `y = rx` we get `nu_(sy) <=_eps nu_(r^(-1) y)`. From `l = s^(-1) r^(-1)` with `y = r^(-1) x` we get `nu_(s^(-1) y) <=_eps nu_(ry)`. Both hold for most `y`. Use them also at `zy`, where `s z y = s^(-1) y` and `s^(-1) z y = s y`. This gives `nu_(s^(-1) y) <=_eps nu_(z r^(-1) y)` and `nu_(sy) <=_eps nu_(z r y)`. Take averages of two:

    m_(sy) <=_eps m_(ry)    and    m_(sy) <=_eps m_(r^(-1) y)      for most y.          (2)

Put `S(y) = Phi(m_(sy), m_y)`. Since `m_(ssy) = m_(zy) = m_y`, we have `S(sy) = Phi(m_y, m_(sy)) = -S(y)`. By (2), and by (2) at `ry`,

    S(y)  <= Phi(m_(ry), m_y) + 2 eps,
    S(ry) =  Phi(m_(s r y), m_(ry)) <= Phi(m_y, m_(ry)) + 2 eps,                        (3)

so `S(y) + S(ry) <= 4 eps`. By Lemma 1 the average of `|S|` is at most `C eps`. And (3) says `|Phi(m_(ry), m_y)| <= |S(y)| + |S(ry)| + 2 eps`, so the average of `|Phi(m_(ry), m_y)|` is at most `C eps` too.

## Step 3. Three laws that cannot be told apart

Fix `y` and write `A = m_y`, `B = m_(ry)`, `D = m_(r^2 y)`, `P = m_(sy)`. For most `y` we have `P <=_eps B`, `P <=_eps D`, and the same with the three letters rotated. Let `delta(y)` be the largest of

    |S(y)|, |S(ry)|, |S(r^2 y)|, |Phi(B, A)|, |Phi(D, B)|, |Phi(A, D)|.

Its average is at most `C eps`.

**Lemma 2.** Let `alpha, beta, gamma` be the distribution functions of `A, B, D`, for example `alpha(i) = A(a <= i)`. Then for most `y` the numbers `|alpha - beta|`, `|beta - gamma|`, `|gamma - alpha|` are at most `C sqrt(delta(y) + eps)` everywhere.

*Proof.* Let `pi` be the distribution function of `P`. Then `pi >= max(beta, gamma) - eps`. By (1),

    2 delta >= Phi(B, A) - Phi(P, A) = sum_i A(i) [ (pi - beta)(i) + (pi - beta)(i-1) ],

and `pi - beta >= (gamma - beta)^+ - eps`. The same with `D` in place of `B` gives the other sign. So with `eta = 4(delta + eps)`

    sum_i A(i) [ |beta - gamma|(i) + |beta - gamma|(i-1) ] <= eta,                      (4)

and the same for `B` with `|gamma - alpha|`, and for `D` with `|alpha - beta|`.

Let `w = alpha(i_0) - gamma(i_0) > 0` be the largest difference of two of the three functions at some `i_0`; the three letters play the same role in (4), so we may name them like this. We show `w^2 <= 2 eta`.

*Case 1: `alpha - beta >= w/2` at `i_0`.* Put `b = alpha - beta` and `c = alpha - gamma`. At `i_0` both are positive and `bc >= w^2/2`. Follow `bc` to the right. We have `b(i) - b(i-1) = A(i) - B(i)` and `c(i) - c(i-1) = A(i) - D(i)`, so

    (bc)(i) - (bc)(i-1) =  (1/2) A(i) [ b(i) + b(i-1) + c(i) + c(i-1) ]
                         - (1/2) B(i) [ c(i) + c(i-1) ] - (1/2) D(i) [ b(i) + b(i-1) ].

By (4) the terms with `B` and `D` add up to at most `eta` in absolute value over all `i`. As long as `b` and `c` stay positive, the term with `A` is not negative. Suppose `w^2/2 > eta`. Then `b` and `c` stay positive for ever. Indeed, let `i` be the first place where one of them is not positive, say `b(i) <= 0`. Then `B(i) >= b(i-1)`. If `c(i) <= 0` too, then `D(i) >= c(i-1)`, and this step alone uses up at least `b(i-1) c(i-1)` in (4), more precisely in the sum of the absolute values of the two terms above. If `c(i) > 0`, then `D(i) >= c(i-1) - c(i)`, and the step uses up at least
`(1/2) b(i-1) (c(i) + c(i-1)) + (1/2) b(i-1) max(0, c(i-1) - c(i)) >= b(i-1) c(i-1)`. In both cases the total used is at least `w^2/2 > eta`, a contradiction. So `bc >= w^2/2 - eta > 0` for all `i >= i_0`. But `b` and `c` tend to 0.

*Case 2: `alpha - beta < w/2` at `i_0`.* Then `beta - gamma > w/2` at `i_0`. Follow `(alpha - gamma)(beta - gamma)` to the left. Going left, `D` raises both factors, `A` lowers the first and `B` the second, so the argument is the same. QED

By (1) and `Phi(P, B) = - Phi(B, P)`, the numbers `Phi(P, A)`, `Phi(P, B)`, `Phi(P, D)` differ by at most twice the bound of Lemma 2. Since `|Phi(P, A)| = |S(y)| <= delta(y)`,

    |Phi(m_(sy), m_(ry))| + |Phi(m_(sy), m_(r^(-1) y))| <= C sqrt(delta(y) + eps)     for most y.

The average of the right side is at most `C sqrt(eps)`, by Jensen. With `y = rx` we have `m_(sy) = m_(ux)` and `m_(r^(-1) y) = m_x`. With `y = r^(-1) x` we have `m_(sy) = m_(s^(-1) y) = m_(lx)` and `m_(ry) = m_x`. This is part 2.

## Step 4. Part 1

`X` is finite, so we may replace `h` by a function with integer values that puts the places in the same order. Let `nu_x` be the point mass at `h(x)`. Then `m_x` is the uniform measure on the pair `{h(x), h(zx)}`. Now the hypothesis holds without error, `nu_(ux) <=_0 nu_x` and `nu_(lx) <=_0 nu_x`, for most `x`. So for most `y` all inequalities of Steps 2 and 3 hold with 0 in place of `eps`.

`4 S(y)` is an integer, and the average of `|S|` is at most `C eps`. So `S(y) = S(ry) = S(r^2 y) = 0` for most `y`. By (3), `Phi(m_(ry), m_y) = 0`, and the same with the letters rotated. So `delta(y) = 0`, (4) holds with `eta = 0`, and Lemma 2 gives `A = B = D`. We have `P <=_0 A` and `Phi(P, A) = 0`, and we claim `P = A`.

*A count of signs.* Let `P` and `A` be uniform on pairs `p_1 <= p_2` and `q_1 <= q_2`. Then `p_1 <= q_1`, `p_2 <= q_2`, and

    4 Phi(P, A) = sgn(p_1 - q_1) + sgn(p_1 - q_2) + sgn(p_2 - q_1) + sgn(p_2 - q_2).

If `p_1 < q_1`, the first two terms are -1, the third is at most 1 and the last at most 0. If `p_1 = q_1` and `p_2 < q_2`, the first is 0, the second and the last are -1, and the third is at most 1. So `Phi(P, A) <= -1/4` unless `P = A`.

So for most `y` the four measures `m_(sy), m_y, m_(ry), m_(r^2 y)` are equal, hence `m_(ux) = m_x` and `m_(lx) = m_x` for most `x`. For most `x` also `h(ux) <= h(x)`, `h(uzx) <= h(zx)` and `uzx = zux`. The sums `h(ux) + h(zux)` and `h(x) + h(zx)` are equal, so `h(ux) = h(x)`. The same for `l`.

The power 1 is best possible: on a set with `n` points on which `SL_2(Z)` acts transitively let `h` be 1 at a point that is not fixed by `u`, and 0 elsewhere. The hypothesis fails at no more than two points, and `h` changes along `u` at one point or more. QED

## Corollary 1

Let `Q` be an amenable group generated by a finite set `P`, let `S` be the set of all products of elements of `P`, with 1 included, and suppose that `p^(-1)` is not in `S` for some `p` in `P`. Write `y <= x` if `y` is in `Sx`. This relation is reflexive and transitive. Let `F` be a finite set that is almost invariant under `P` from the left, and let `h : F -> R` be constant on the classes `y <= x <= y` and strictly monotone between different classes that are comparable. Complete the partial maps `x -> qx` of `F` to bijections. For most `x` in `F` the relations of `Q` that we fix in advance hold, `h(qx) <= h(x)` for all `q` in `P`, and `h(px) < h(x)`, since `x` is not in `Spx`. So part 1 of the theorem fails for `Q`, and for every group that maps onto `Q`, with `P` replaced by preimages. For `SL_2(Z)` it holds.

## Corollary 2

Suppose that there is such a random order `<`. For an element `q` let `q` act on orders by: `g` is below `g'` in `q<` if `gq < g'q`. The law is invariant. From `ug < g` with `g = r^(-1)` and `lg < g` with `g = r`, and from the same with `g` multiplied by `z`, we get, as in Step 2,

    max(s, s^(-1)) < max(r, rz)    and    max(s, s^(-1)) < max(r^(-1), r^(-1) z).

Let `S = 1` if `max(s, s^(-1)) > max(1, z)`, and `S = -1` otherwise. These are maxima over disjoint pairs, so `S` changes sign when `s` acts, and its mean is 0. If `S = 1`, then `max(1, z) < max(s, s^(-1)) < max(r, rz)`. The right inequality of the display, multiplied by `r` (it holds for all translates), says `max(sr, s^(-1) r) < max(1, z)`. So `max(sr, s^(-1)r) < max(r, zr)`, and `S = -1` after `r` acts. So `S + S∘r <= 0`, with mean 0, and `S = - S∘r` almost surely. As in Lemma 1, `S = -S`, a contradiction. QED

## Corollary 3

For `i != j` the matrices `e_ij(1)` and `e_ji(1)` lie in a copy of `SL_2(Z)` in `SL_n(Z)` and are its two shears, up to the names of the two coordinates. An `eps`-action of `SL_n(Z)`, for a list of relations that contains those of the copies, is an `eps`-action of each copy, so part 1 of the theorem gives the first statement. A random total order as in the second statement, restricted to one copy, would contradict Corollary 2. QED
