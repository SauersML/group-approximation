# Exact orders, chapter 3. The number of contacts, and the upper bound
**Status, 17 December 2026: a written proof, final acceptance still missing.** Chapter 3 of 4 for the open question `shortest-routes-in-proximity-networks-have-kpz-exponents`. Two readers, AI agents who did not write it, have read every line of an earlier version independently. Both found the same misstated condition (chapter 3, (2.2)). One estimate was written for the line through the two ends instead of the segment between them (chapter 3, Corollary 5.2); one reader pointed it out, the other had missed it. The rest were small inaccuracies. All this is corrected here. The proofs of `mu > 1` and of the power lower bound (chapter 2, Section 7) were added afterwards. Until both readers have accepted this version, it proves nothing for this graph.

We prove `J(h) <= C h^C` for all `h >= h_1` with constants that do not depend on `n, a, b`, and then `q(n) <= C n^(1/3)`. The plan is that of Sections 2 and 5 to 8 of `growth.tex` (github.com/scottnarmstrong/FPP-fluctuations). What changes: irregular places are admitted
everywhere except near the contact itself, and the network has no upper bound for local costs.

`h` is a large power of 2. Constants called `C` may be exponents of `h`.

## 1. Contacts with two tolerances

For `g >= h^6` let **`E_q(h,g,c)`** be the event that `I(q) <= h`, that `B(x_q,h)` contains points of `M_n` of both types, and that `D(x) + V(x) <= U + g` for some `x in M_n ∩ B(x_q,h)`. So `E_q(h,c) = E_q(h,h^6,c)`. On this event let `x(q)` be such a point (chosen by a fixed rule), and `r(q) = D(x(q))`, the *time* of the contact.

**(1.1)** If `I(q) <= h` and `h' >= h` is a power of 2, two points of `M_n` in `B(x_q, 1.45h')` are joined at a cost `<= h'^5/2`, by Lemma 6.1 of chapter 1.

**(1.2)** At a contact, `A(x) <= D(x) + h^5` and `B(x) + c <= D(x) + h^5` for `x = x(q)`, because there are points of both types nearby. So `A(x) + V(x) <= U + 2g <= F(a) + 2g`, `B(x) + c + V(x) <= U + 2g`, and `|F(a) - F(b) - c| <= 2g`.

**(1.3)** `J(h) <= C h^6 (n + h^6)^2`: by (1.2) the contacts lie within `mu(F(a) + 2h^6) + h` of `o_a`, `E F(a)^2 <= C n^2`, and for each `w` the set of possible `c` has length `<= 4h^6`.

**Lemma 1.1 (contacts with similar times are close).** For contacts `q, q'` at the same `h, g, c`: `|x_q - x_(q')| <= C (g + |r(q) - r(q')|)^5`. So at most `C(g + t)^10` contacts have their times in a given interval of length `t`.

*Proof.* Let `p = x_q`, `p' = x_(q')`, `t = |r(q)-r(q')|`. For `q` take shortest routes from `o_a` to a point of type A in `B(p,h)`, from `o_b` to a point of type B in `B(p,h)` (*prefixes*), and from `x(q)` to the right face (*tail*). The same for `q'`. On a prefix for `q'` that ends in `y'`, `D(x) = D(y') - d(x,y') <= r(q') + h^5 - d(x,y')`. On the tail of `q`, `D(x) >= U - V(x) >= r(q) - g + d(x(q),x)`.

*Crossings.* The routes lie in a planar map; if two of them cross, they have a common point. Prefixes of different type have none, since all their points have the type of the end. If a prefix for `q'` and the tail of `q` have a common point `x` (here `q' = q` is allowed), then `d(x(q),x) + d(x,y') <= t + g + h^5`. So `x` is within `R/2` of `p` and of `p'`, where `R` is the least power of 2 above `C_1(g + t)`.

*Wrong discs.* Suppose `|p-p'| > C_2 R^5`. By the last sentence only routes for the same contact can have common points, and these lie in its disc of radius `R/2`. If a point `x` of a prefix for `q` is in the closed disc `B(p',R)`, then `D(x) >= r(q') - R^5` by (1.1) and `D(x) <= r(q) + h^5 - m(|p-p'| - R - h)`; this is impossible. If `x` is on the tail of `q`, `D(x) >= r(q) - g + m(|p-p'|-R-h)` and `D(x) <= r(q') + R^5`; impossible too. So the routes for `q` avoid the
closed disc of radius `R` around `p'`, and vice versa. In particular `o_a, o_b` are in neither disc.

*A forbidden map.* Prolong the prefixes from `o_a` and `o_b` horizontally to the left, the tails from their ends on the right face horizontally to the right, and join the two tails far away. These lines are outside `S` and move away from `p` and `p'`; so they do not enter a disc whose routes they do not belong to. Go along each route from outside towards its contact and stop at the first point of the closed disc of radius `R` around it. We get three disjoint connected sets: the two prefixes from `o_a`, the two from `o_b`, the two tails. Each of them touches both
discs and is accessible from infinity. Joining them to the two centres and to a point at infinity draws `K_(3,3)` in the plane, which is impossible. QED

## 2. The change

**Parameters.** By Corollary 7.2 of chapter 2, applied to `h^2`, at least `c log h` of the intervals `(2^j,2^(j+1)]` inside `[h^200, h^8000]` contain a record `s`, and `R(s) >= h^8` for them. For such an `s` let

    k = ceil(A_* log h),   l = ks,   H = k R(s),   W = (lH)^(1/2) = k w(s).

So `h^6 = o(H)`, `H = o(l)`, `W = o(l)`. Fix `0 < g_0 <= min(1,c_1)/2` with `c_1` from Lemma 6.1 of chapter 2, and `th = g_0/100`. The constants `B_2, N, P, gamma, G, delta, nu, A_*` are chosen later, in the order: `B_2`; then `N, P` large; `gamma` small; `G` large; `delta` small; `nu` small (Lemma 3.2); `A_*` large. (`B_2` depends only on the estimates of chapter 2 and `p_1`.)

Let `q` be a contact at `(h,h^6,c)`, `p = x_q` at distance `> h^10000` from both faces, `x_0 = x(q)`, `r = D(x_0)`, and `p_A, p_B in B(p,h)` points of the two types. For a unit vector `e` from a fixed net of at most `C l^2` vectors with mesh `l^(-2)` let `xi(x) = (x-p).e`, `eta(x) = (x-p).e'`, `e'` the quarter turn of `e`. For a sign `sg` let

    X = { P l <= xi <= (P+1) l,  |eta - sg N W| <= W },     X^ = the closed h-neighbourhood of X,

`z_-, z_+` the centres of the two short sides of `X`. The points of `w` in `X` are replaced; the new quantities get a prime.

**Conditions on the old map.**

    | d(x,y) - |x-y| | <= delta H     for all x, y in M_n ∩ B(p, 2Gl);                                          (2.1)
    *(2.2)* all squares of side h/400 of a fixed grid that meet { h/10 <= dist(x,X) <= 9h/10 } are good, and every disc of
            radius h/2 which does not meet X, with centre at distance between Pl/2 and 2Pl from p, holds a point of w.

Since `p` is far from the faces, `d` in (2.1) is the free cost. By (2.2) and the proof of Lemma 4.1(1),(2) of chapter 1, which uses only that the inner set is convex, **the old and the new map agree outside `X^`.**

**Conditions on the new map.**

    d'(x,y) >= |x-y| - B_2 H                   for x, y in M'_n ∩ X^ ;                                            (2.3)
    d'(x,y) <= l - g_0 H                       for some x within h' of z_-, y within h' of z_+ ;                    (2.4)
    d'(x,y) <= K_2(|x-y| + h')                 for x, y in M'_n within 10 gamma H of z_-, and also for z_+ ;       (2.5)
    I'(q) <= h.                                                                                                      (2.6)

Here `h' = s^(alpha/2)`, which is `o(R(s))` and larger than `h`.

**Proposition 2.1.** Let `q` be as above, with (2.1). There are `e` in the net and a sign `sg` such that for *every* filling of `X` with (2.2) to (2.6): `E'_q(h, th H, c)` holds, and `r'(q') <= r'(q) + C l` for all `q'` with `E'_(q')(h, th H, c)`.

*Proof.* **The old map near `p` is linear.** Let `x_+` be the first point of the tail of `x_0` at distance `E = G l` from `p`. Take the vector `e` of the net nearest to `(x_+ - p)/E`; the difference does not matter. Then for `x in M_n`, `|x-p| <= E/3`, and for each of the functions `J = A, B+c, D`

    |J(x) - r - xi(x)| + |V(x) - V(x_0) + xi(x)| <= C_2 ( h^6 + delta H + eta(x)^2/E ),                            (2.7)

`C_2` independent of `N, P, G, delta`. *Proof.* Going through `x_+`, `V(x) <= |x-x_+| + delta H + V(x_+)` and `V(x_0) = d(x_0,x_+) + V(x_+)`; this bounds `V(x)` from above. As `J(x) + V(x) >= U >= r + V(x_0) - h^6`, it bounds `J` from below. Let `x_-` be a point at distance `E` from `p` on the shortest route from the source of `J` to `p_A` or `p_B`. By (1.1), `J(x_-) + d(x_-,x_0) <= r + 2h^5`, and `J(x_-) + d(x_-,x_+) + V(x_+) >= U`. So
`d(x_-,x_0) + d(x_0,x_+) <= d(x_-,x_+) + C h^6`, and by (2.1) `2E - |x_- - x_+| <= C(h^6 + delta H)`. Hence `xi(x_-) = -E + O(h^6 + delta H)`, `eta(x_-)^2 <= C E (h^6 + delta H)`, and `|x-x_-| <= E + xi(x) + C(h^6 + delta H + eta(x)^2/E)`. The way through `x_-` bounds `J(x)` from above, and `D + V >= U` bounds `V(x)` from below.

Let `P >= 20`, `G >= 100P`. In `|xi| <= (P+10) l`, `|eta| <= 2NW` we want the right side of (2.7) to be `<= gamma H`, where

    gamma <= min( th/100, N^2/(1000 P), g_0/(1000 K_2) ).                                                         (2.8)

As `eta^2/E <= 4 N^2 H/G`, a large `G` and a small `delta` do it.

**Which sign.** For `sg = +1, -1` let `Y_sg` be the set of points of `M_n` with `xi = (P-2) l`, `|eta - sg N W| <= NW/2`. *Claim: for one of the signs all points of `Y_sg` have type A.* Let `f` be the curve that consists of the prefix from `o_a` to `p_A`, a route from `p_A` to `x_0` of cost `<= h^5`, and the tail from `x_0` to the right face. Suppose `y in Y_sg` with `B(y) + c <= A(y)`, and let `f_y` be a shortest route from `o_b` to `y`. Then `B + c <= A` on `f_y`, so `f_y` does not meet
the prefix. On the rest of `f`, `D(x) >= r + d(x_0,x) - 2h^6`. If `f_y` met it in `x`,

    D(y) = D(x) + d(x,y) >= r + d(x_0,y) - 2h^6 >= r + xi(y) + N^2 H/(12P) - 2 delta H - 2h^6,

against (2.7) and (2.8). So `f_y` and `f` have no common point; both lie in the planar map, so they do not cross. If the claim is false, there are such `y_+ in Y_(+1)`, `y_- in Y_(-1)`. The routes to `y_+` and `y_-` and the segment `y_- y_+` form a closed curve in `S`. We count the points where `f` crosses it; they lie on the segment. On the prefix and the connection `D <= r + 2h^5`, on the points of `M_n` in the segment `D >= r + (P-2)l - gamma H`: no crossing. On the tail behind
`x_+`, `D >= r + E - delta H - 2h^6`: no crossing. For `x` on the tail between `x_0` and `x_+`, `|x-x_0| + |x_+-x| <= |x_+-x_0| + 3 delta H`, so `|eta(x)| <= C (delta E H)^(1/2) + C h < NW/4`, if `delta` is small depending on `G`. This part leads from `xi <= h` to `xi >= E - Ch`, so it crosses the line `xi = (P-2)l` an odd number of times, always inside the segment. (Almost surely no vertex lies on the line, and no edge is parallel to it.) So `f` crosses the closed curve an odd number of times. But both ends of `f` lie on the
boundary of `S` and not on the curve, and the curve lies in `S`; so they are in the unbounded component of its complement, and the number is even. Contradiction. We fix a sign with the claimed property.

**What the change keeps.** A route in the new map is a route of the old map until it first visits `X^`. By (2.7) the value (cost, plus `c` when starting in `o_b`) of a route at a point of `X^` is at least `r + P l - h - gamma H` when it first gets there. So `D'(x_0) = r`; the points `p_A, p_B` keep their types; for `y in Y_sg`, `D'(y) = D(y)`, and `y` keeps type A. The shortest routes from `x_0` to `y in Y_sg` do not visit `X^`, so

    d'(x_0,y) <= xi(y) + C N^2 H/P + 2 delta H.                                                                    (2.9)

**All good routes use the crossing.** Take `v_-, v_+ in M_n` within `h` of `z_- - 4 gamma H e` and `z_+ + 4 gamma H e` (there are such points by (2.2)). By (2.7), `D(v_-) <= r + P l - 2 gamma H - h`, less than at any first visit to `X^`; so `D'(v_-) <= D(v_-)`. Also `V(v_+) <= V(x_0) - (P+1) l - 2 gamma H - h`, less than `V` anywhere in `X^`; so `V'(v_+) <= V(v_+)`. With (2.4) and (2.5)

    U' <= D(v_-) + V(v_+) + l - g_0 H + 12 K_2 gamma H <= U + h^6 - g_0 H + 12 K_2 gamma H <= U - 3 g_0 H/4.       (2.10)

A route that does not visit `X^` has value `>= U`. So every route in the new map with value `<= U' + 2 th H` visits `X^`. Let `z, z'` be its first and last points in `X^`, `t_z` its value at `z`. The last part costs at least `V(z') >= V(x_0) - xi(z') - gamma H`, the middle part at least `xi(z') - xi(z) - B_2 H` by (2.3). As `U' + 2 th H <= U <= r + V(x_0)`,

    t_z <= r + xi(z) + (B_2 + 1) H.                                                                                (2.11)

*Every such route passes through `Y_sg` before `z`.* Let `u` be a point before `z`, at distance `<= 5l` from `z`. Then `t_z >= D(u) + d(u,z) >= r + xi(u) + |z-u| - C_2(h^6 + delta H + eta(u)^2/E) - delta H`. So `|z-u| - (xi(z)-xi(u)) <= C_3 H + C_2 eta(u)^2/E`, with `C_3` independent of `N, P, G`. Multiply by `|z-u| + xi(z) - xi(u) <= 10 l`: with `x = |eta(u)-eta(z)|` and `|eta(z)| <= 2NW`,

    x^2 <= 10 C_3 W^2 + (20 C_2/G) x^2 + (80 C_2 N^2/G) W^2 ,   so  x <= C_4 W  for G large,

`C_4` independent of `N, P, G`. The sources are far away. So the route has a last point `u` at distance `5l` from `z` before `z`; there `xi(z) - xi(u) >= 5l - O(H)`, so `xi(u) < (P-2) l`. Between `u` and `z` the route crosses the line `xi = (P-2)l`, in a point `y` with `|eta(y) - sg N W| <= (C_4 + 2) W <= NW/2`, if `N >= 2C_4 + 4`. So `y in Y_sg`.

**Conclusion.** Take a shortest route for `U'` and such a point `y` on it. Then `V'(y) = U' - D'(y)`, and by (2.9), (2.7)

    D'(x_0) + V'(x_0) <= r + d'(x_0,y) + U' - D'(y) <= U' + (C N^2/P + 2 delta + gamma) H <= U' + th H,

if `P` is large depending on `N`. With (2.6) and the types of `p_A, p_B` this is `E'_q(h, th H, c)`. Now let `E'_(q')(h, th H, c)` hold and let `x` be a point of type B in `B(x_(q'),h)`. Go from `o_b` to `x` by a shortest route, and then to the right face. By (1.1) the value is `<= U' + th H + 2h^5 <= U' + 2 th H`. So this route visits `X^`, and before that it passes a point of type A. All points up to `x` have type B; so `X^` is visited after `x`, and `D'(x) <= t_z`. Hence `r'(q') <= t_z + h^5 <= r + C l`, and `|r'(q) - r| <= h^5`.
QED

## 3. The right scale

Fix a cell `q` with `p = x_q` at distance `> h^10000` from the faces. In each dyadic interval that contains a record in `[h^200,h^8000]` choose one. Index them by `i`, `2^i < l <= 2^(i+1)`, keeping one for each `i`. The set `II` of indices has between `c log h` and `C log h` elements.

**Lemma 3.1 (the chance for a crossing).** Let `B_2` be large (depending on the estimates of chapter 2 and on `p_1`), then `P >= C`, then `A_*` large. For `i in II`, outside an event of probability `<= exp(-ck)`, for all candidates `X` at `i`: (2.2) holds, and for a filling of `X` by new points, (2.3), (2.4), (2.5) and "`O'_a(p)` for all `a in [Pl/8, 2Pl]`" hold together with conditional probability `>= p_1^k/2`. This test depends on `w` at distances between `Pl/16` and `16 P l` from `p` only.

*Proof.* In `X` place `k` copies of the rectangle of Lemma 6.1 of chapter 2 one after the other along the middle line; this is possible since `W = k w(s) >= B_1 w(s)`. With probability `p_1^k` each of them has a certified route, whatever is outside. If moreover any two points within `4h'` of a common end of two copies are joined at a cost `<= C h'`, we get (2.4), since `k C h' = o(H)`. The new map as a whole has the law of the old one. So the following have small probability, on the average over the old points:

* some of these connections fail, or (2.5), or `O'_a(p)` for one of the `a`: at most `l^C exp(-c h^(1/25))`, by Lemma 6.2 of chapter 1;
* (2.3) fails: at most `C l^C exp(-c_0 B_2 k)`, by Lemma 4.1 of chapter 2 with `u = B_2/2`, distances `<= 3l`, and local errors.

Let `f_X` be the conditional probability that one of these occurs. `P(f_X > p_1^k/2) <= 4 C l^C exp(-(c_0 B_2 - |log p_1|) k)`. Choose `c_0 B_2 > 2 + |log p_1|`. Since `l <= h^8001`, and there are `<= C l^2` candidates, `A_*` large absorbs the powers of `l`. (2.2) fails with probability `<= l^C exp(-c h^(1/5))`. All these costs are decided within `C l` of `X`, outside an event `N_a^c` of chapter 2 with `a = 2l`; count it as a failure too. For `P` large the distances from `p` are as stated. QED

**Tests in rings.** Let `r_j = 2^j >= h`. Let `N*_j` be the event that `N_a(x)` of chapter 2 holds with `a = c_6 r_j` for all `x` of a net in the ring `r_j <= |x-p| <= 2r_j`; it is decided at distances between `r_j/2` and `4r_j` from `p`, and `P(N*_j fails) <= e^(-c r_j)` for large `h`. For `r_j >= h^5` let

    Z_j = sup | T(x,y) - |x-y| | / ( k R(r_j/k) )   over r_j <= |x-p| <= 2r_j, |x-y| <= c_6 r_j   (x, y points of the plane or of roads),

and `Z_j = infinity` if `N*_j` fails. (All points of the plane are admitted, so that a segment may be divided anywhere. In particular the distance from `x` to its nearest vertex `x*` is at most the error allowed, since `T(x,x*) = 0`.) For `h <= r_j < h^5` let `Z_j = 0` or `infinity`, according to `N*_j`. By Lemma 4.1 of chapter 2, for every `nu > 0`, if `A_*` is large depending on `nu`,

    P(Z_j > u) <= exp(-c(nu) u k) + e^(-ch)     for u >= nu.                                                          (3.1)

**Lemma 3.2.** There is a constant `C_5`, depending on `G`, and `nu > 0`, such that (2.1) holds for the index `i` if `I(q) <= h` and

    Z_j <= nu 2^((alpha/2)(i + C_5 - j))     for all j <= i + C_5 with r_j >= h.                                        (3.2)

*Proof.* On `I(q) <= h` and `N*_j` for all these `j`, two points of `M_n` in `B(p,2r_j)` are joined at a cost `<= C r_j + h^5`: go outwards from ring to ring, with (1.1) in `B(p,1.45h)`. In particular two points of `B(p,2h^5)` are joined at a cost `<= C h^5`. Let `x, y in M_n ∩ B(p,2Gl)`. For the upper bound follow the segment `xy`, for the lower bound a shortest route. The part between the first and the last visit to `B(p,h^5)` counts as one piece, with an error `<= C h^5`. Cut the rest: from a point
in the ring `r_j <= |.-p| < 2r_j` go on until the distance `c_6 r_j` is reached. Every full piece costs at least `c r_j` and lies in `B(p,3r_j)`, and by what was said a shortest route spends at most `C r_j` between its first and last visits there. So a bounded number of pieces starts in each ring. The sum of the errors is at most

    C h^5 + C nu k sum over j <= i+C_5 of R(r_j/k) 2^((alpha/2)(i+C_5-j)) <= C h^5 + C(G) nu k R(s),

because `R(r_j/k) <= C 2^(-alpha(i-j)) R(s)` for `j <= i`, and Proposition 3.3 of chapter 2 covers the last `C_5` rings. As `h^5 = o(H)`, choose `nu` small. QED

**Lemma 3.3.** There is an event `Bad_q`, decided by `w` in `B(p, h^9000)`, with `P(Bad_q) <= exp(-c (log h)^2)`. If `I(q) <= h` and `Bad_q` does not occur, there is an index `i in II` for which (2.1) and the test of Lemma 3.1 hold.

*Proof.* `Bad_q`: for no `i in II` both (3.2) and the test of Lemma 3.1 hold. For each `j` let `N_j` be the number of `i in II` for which the inequality of (3.2) at `j` fails, plus 1 if `j in II` and the test of Lemma 3.1 fails at `j`. If `N_j >= t >= 2`, some inequality fails with `i + C_5 - j >= t-2`. So `P(N_j >= t) <= exp(-c k 2^((alpha/2)(t-2))) + e^(-ch)`, and `P(N_j >= 1) <= C e^(-ck)`. As `N_j <= C log h`, the terms `e^(-ch)` add at most `exp(C (log h)^2 - ch)` to an exponential moment,
and for a small constant `t_0`, `E exp(t_0 k N_j) <= 1 + e^(-ck)`. `N_j` depends on `w` at distances between `c r_j` and `C r_j` from `p`; so for `j` in one residue class modulo a constant `b` the `N_j` are independent. On `Bad_q` the sum of the `N_j` over one of the classes is at least `|II|/b`. Hence

    P(Bad_q) <= b e^(-t_0 k |II|/b) (1 + e^(-ck))^(C log h) <= exp(-c (log h)^2).      QED

## 4. The recursion

**Proposition 4.1.** There are `C, h_1`, independent of `n, a, b`, with `J(h) <= C h^C` for `h >= h_1`.

*Proof.* We show for large `h`

    J(h) <= h^C + exp(-c (log h)^2) J(h^63000).                                                                     (4.1)

*Near the right face.* Let `p` have distance `<= h^10000` from it. By Lemma 6.1 of chapter 1 at the scale `2h^10000 >= I(q)`, `V(x(q)) <= h^C`. So `U - h^C <= r(q) <= U + h^6`, and by Lemma 1.1 there are at most `h^C` such contacts for given `c`. For given `w`, `c` lies in a set of length `<= 4h^6` by (1.2).

*Near the left face.* Let `p` have distance `<= h^10000` from it. The cells with `|p-o_a| <= h^20000` are few; use (1.2) again. For the others, `d_0 = |p-o_a|`, (1.2) gives a route from `o_a` through `x(q)` to the right face of cost `<= F(a) + 2h^6 <= F(a) + (d_0/2)^(1/2)`, and `(x(q)-o_a).e_1 <= h^10000 + h < |x(q)-o_a|/2`. By Lemma 5.1 of chapter 2 the probability of this event, which does not depend on `c`, is `<= C exp(-c d_0^sigma)`. Multiply by `4h^6` and sum over the cells.

*Inside, tests succeed.* Let `L_(q,i)(c)` be the event that `E_q(h, th H, c)` holds and `r(q) >= r(q') - C l` for all `q'` with `E_(q')(h, th H, c)`; `H, l` belong to `i`. Let `E_q(h,c)` hold without `Bad_q`. Then Lemma 3.3 gives an `i`, and Proposition 2.1 a candidate `X`, such that a new filling of `X` gives `L_(q,i)(c)` with conditional probability `>= p_1^k/2`; for (2.6) note that `In_h(q)` and `O_a(p)` for the other `a` are not touched. Sum over all candidates and all `i`: a map with a new
filling has the same law, so

    P(E_q(h,c) without Bad_q) <= 2 p_1^(-k) sum_i C l^2 P(L_(q,i)(c)).

For given `w, c, i` the times of all `q` with `L_(q,i)(c)` lie in one interval of length `C l`. By Lemma 1.1 their number is `<= h^C`, and by (1.2) `c` lies in a set of length `<= 4 th H`. So the integral over `c` of the sum over `q` is `<= h^C`, since `p_1^(-k) <= h^C`.

*Inside, tests fail.* `Bad_q` is decided in `B(p,R_0)`, `R_0 = h^9000`, and `E_q(h,c) ⊂ E_q(R_0,c)`. Corollary 7.2 of chapter 1 with `Y_q = Bad_q` gives at most `2 exp(-c (log h)^2)(J(R_0^7) + R_0^22)`. This proves (4.1).

*Iteration.* Let `C_7` be the exponent in (4.1), `d = C_7 + 1`, `j(h) = J(h) h^(-d)`. For large `h`, `j(h) <= 1/2 + j(h^63000)/2`. By (1.3), `j(u) <= C(n)` for all `u`, if `d >= 18`. So `j(h) <= 1`. QED

**Corollary 4.2.** `E (F(a) - F(b))^2 <= C|a-b|` for all integers `a, b` and all `n >= 1`.

*Proof.* `J` is monotone, so `J(R^7) <= C R^C` for all `R >= a_0`. By Proposition 8.1 of chapter 1 each unit step costs at most a constant. (For `n < a_0` the left side is `<= C(1+|a-b|)`, trivially.) QED

## 5. The upper bound

**Theorem 5.1.** `| T_s - s |_1 <= C s^(1/3)` for all `s >= 1`.

*Proof.* Suppose `q(n)/n^(1/3)` is unbounded. It takes new maxima at a sequence `n -> infinity`. As `1/3 > alpha`, these are records for large `n`. Put `Q = q(n) = R(n)`, `W = (nQ)^(1/2)`. Then `W/Q^2 = (q(n)/n^(1/3))^(-3/2) -> 0`.

Let `H` be large and fixed, `b = ceil(6HW)`. For `j = 0, b` let `X_j = (F(j) - n)/Q`. Let `F*(j)` be the smallest cost of a route from `o_j` to the right face which meets only cells `q'` with `B(x_(q'),rho(q')) ⊂ {|x_2 - j| <= 2HW}`, and `Y_j` the value of `(F*(j)-n)/Q`, cut off at `H` and `-H`. `Y_0` and `Y_b` are independent. By Lemma 6.2 of chapter 2, `F*(j) = F(j)` outside an event of probability `<= C e^(-cH^2) + o(1)`, and `E X_j^4 <= C`. So

    limsup ( E (X_j - Y_j)^2 )^(1/2) <= C/H + C H e^(-cH^2),        so   limsup |Cov(X_0,X_b)| -> 0   for H -> infinity.

By stationarity and Corollary 4.2, `2 Var F(0)/Q^2 = E(X_0-X_b)^2 + 2 Cov(X_0,X_b) <= C(1+6HW)/Q^2 + 2 Cov(X_0,X_b)`. Let `n -> infinity`, then `H -> infinity`: `Var F(0) = o(Q^2)`. But `E F(0) >= n - C (log n)^C` and `P(F(0) <= n - c_1 Q/2) >= p_1/2` by Corollary 5.2 and Lemma 6.2 of chapter 2. This is a contradiction. QED

**Corollary 5.2.** For `r >= 1`: `0 <= E D_r - mu r <= C r^(1/3)`, `sd(D_r) <= C r^(1/3)`, and for `1 <= H <= c r^(1/3)` every shortest route stays within `H r^(2/3)` of the segment from `0` to `r e_1`, outside an event of probability `<= C exp(-c H^2)`.

*Proof.* `D_r = mu T_r`. By Lemma 2.2 of chapter 2 with `alpha = 1/3`, `A_L = C L^(1/3)`, the routes stay within `H r^(2/3)` of the *line* through `0` and `r e_1`. If a route also passes a point `z` which lies more than `H r^(2/3)` beyond an end of the segment, then `|z| + |z - r e_1| >= r + 2H r^(2/3)`, while the errors of `T(0,z)`, `T(z, r e_1)` and `T_r` have norm `<= C r^(1/3)` for `|z| <= C r`. A union over the cells of `z` gives a probability `<= C r^C exp(-c H r^(1/3)) <= C exp(-c H^2)`, as `H <= c r^(1/3)`. (Rename `H`.) QED
