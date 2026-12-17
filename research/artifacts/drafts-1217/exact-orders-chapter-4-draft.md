# Exact orders, chapter 4. The lower bound, all lengths, and the wandering
**Status, 17 December 2026: a written proof, final acceptance still missing.** Chapter 4 of 4 for the open question `shortest-routes-in-proximity-networks-have-kpz-exponents`. Two readers, AI agents who did not write it, have read every line of an earlier version independently. Both found the same misstated condition (chapter 3, (2.2)). One estimate was written for the line through the two ends instead of the segment between them (chapter 3, Corollary 5.2); one reader pointed it out, the other had missed it. The rest were small inaccuracies. All this is corrected here. The proofs of `mu > 1` and of the power lower bound (chapter 2, Section 7) were added afterwards. Until both readers have accepted this version, it proves nothing for this graph.

**Main Theorem.** For the networks of chapter 1 `mu > 1`, and there are `c, C > 0` such that for all large `r`

    c r^(1/3) <= sd(D_r) <= C r^(1/3),        0 <= E D_r - mu r <= C r^(1/3).

Let `T_r` be the largest distance of a point of the shortest route from the segment between its ends. For every `eps > 0` there are `0 < c' < C'` with

    P( c' r^(2/3) <= T_r <= C' r^(2/3) ) >= 1 - eps      for all large r.

Both bounds are proved by contradiction, along subsequences; so none of the constants gets an explicit value. The upper bounds are Corollary 5.2 of chapter 3. For the lower bounds we move one source *away* from the other. The plan of Sections 1 to 5 is that of the draft `research/archive/20261213T021053Z/separating.tex` in github.com/scottnarmstrong/FPP-fluctuations (for bounded densities of unit range, without a Lean proof). Written here: the local scales, the network version of the transfer, a way to let two routes meet at an irregular place (Section 5), and Section 7.

**Order of the constants.** `b_* >= 1` (Section 5); then `C_b` (Lemma 2.2); `B`; small `gamma`, then small `lam`; `k`; then `L` large; `D_*` = first power of 2 above `L^(10^6)`; `R_*` = a power of 2 with `R_* >= D_*^8`; and at last `n -> infinity`. In this chapter `C, c` do not depend on `L, R_*, n, a, b`.

## 1. The coupling

Fix integers `a < b` and a real `c`. We compare `U = min(F(a), F(b)+c)` with `U~ = min(F~(a-R_*), F~(b)+c)`. The exploration is that of Section 8 of chapter 1. The place of a cell with label A is the cell `R_*` below; the place of a cell with label B is the cell itself. Every cell `v` has an independent Poisson content `t(v)`, which is used in `w~` if the place `v` stays free. The labels depend on `w` only.

*Two more fields, on the old coordinates.* `w^A` has in the cell `u` the points of `w` if `u` has label A, and otherwise the points of `t(u - R_* e_2)`, moved up. `w^B` has in `u` the points of `w` if `u` has label B, and otherwise those of `t(u)`.

**(1.1)** `w~, w^A, w^B` *are Poisson processes. Given `w` outside a disc `B(p,R)`, the restrictions of `w^A` and `w^B` to the cells inside the disc are Poisson processes; so is the restriction of `w~` to the cells `v` with `v, v + R_* e_2 ⊂ B(p,R)`.* As in Section 8 of chapter 1: when a cell inside is revealed, it has been decided whether its content or the substitute is used, and both are independent of all that is known.

**(1.2)** *If no cell which meets `B(x_z - R_* e_2, r)` has label B, then `w~` in this disc is `w^A` in `B(x_z,r)`, moved down by `R_*`. If no cell which meets `B(x_z + R_* e_2, r)` has label A, then `w~ = w^B` in `B(x_z,r)`.* In the first case a place there can only be taken by the cell `R_*` above it, if this has label A. The second case is similar.

`I^A(q), I^B(q), I~(q)` are the irregularities with respect to these fields.

## 2. The price of the transfer

**Rough directions.** For a cell `q` and a power of 2 `r` let `Sh_r(q)` be the event that, for all `x, y in M_n ∩ B(x_q, C_0 r)`, every route of `G` from `x` to `y` costs at least `|x-y| - r^(0.95)`, and, if `n >= r/C_0`, `d(x,y) <= |x-y| + r^(0.97)`. By Lemma 4.2 of chapter 2 it fails with probability `<= C exp(-c r^sigma)`; with the event `N_r` of chapter 2 in its definition it is decided in `B(x_q, C r)`. For a source `o` let `Dir(o,R_0)` be the conclusion
of Lemma 5.1 of chapter 2 for `R_0` and all routes from `o` of cost `<= F(o) + b_*`. It fails with probability `<= C exp(-c R_0^sigma)`, and it does not depend on `c`.

**Lemma 2.1 (rough directions).** Let `l_0` be large (depending on `b_*`), `|x_q - o| >= 8 l_0`, and suppose `Sh_r(q)` for all `r >= l_0` and `Dir(o, |x_q-o|/4)`. Let `g` be a route from `o` to the right face of cost `<= F(o) + b_*`, and `x` a point of `g` with `|x-x_q| <= mu + 2`. Then for every point `y` of `g` with `r = |x-y| >= 8 l_0`, the angle between `e_1` and the direction from the earlier to the later of the two points is at most `C r^(-1/100)`.

*Proof.* `d_0 = |x-o|`. Let `z_0` be the last point of `g` on the left face, `f` its end. By `Dir`, `|z_0-o| <= d_0^(0.6)`, the part up to `z_0` stays within `C d_0^(0.6)` of `o`, and `x` comes after `z_0`. After `z_0` the route is free. By `Dir` every point `x'` of `g` with `|x'-o| >= |x_q-o|/4` satisfies `|x'-o| <= 2 (x'-o).e_1 <= 2n`. This holds for `x`; so `|x_q-o| <= 2n + mu + 2`, all of `g` lies in `B(x_q, 5n)`, and `r <= 4n`. By `Sh` at a multiple of `n`, for points `z_0, ..., f` of the route in order the sum of the distances is at most `n + C n^(0.97)`. So a chord between two such points (up to three points between `z_0` and `f`) is longer than its projection to
`e_1` by at most `C n^(0.97)`; if its length is `>= n/8`, its angle with `e_1` is `<= C n^(-0.015)`.

One of `z_0, f`, say `e`, has distance `>= n/2` from `x`. *`y` on the side of `e`.* If `r < n/8`, choose a point `y_1` further on this side at distance `2r` from `x`. The triangle `x, y, y_1` has excess `<= C r^(0.97)`, so by the cosine law the directions from `x` to `y` and to `y_1` differ by `<= C r^(-0.015)`. Repeat until the distance is `>= n/8`, and sum. *`y` on the other side, not before `z_0`.* If `r < n/8`, compare with the point at distance `r` on the side of `e`: the triangle through `x` has excess `<= C r^(0.97)`. *`y` before `z_0`.*
It is within `C d_0^(0.6)` of `z_0`, and `r` is comparable to `d_0`; so its direction differs from that of `z_0` by `<= C d_0^(-0.4)`. QED

**Fences.** Let `h_b` be the least power of 2 with `h_b >= a_0`, `h_b^6 >= b_*`; `R_*` is taken so large that `4 h_b <= R_*/100`. For a cell `q`

    R^A(q) = 4 max(I(q), I^A(q), h_b),    R^B(q) = 4 max(I(q), I^B(q), h_b),    R'(q) = 4 max(I(q), I~(q), 64 R_*).

`q` is *bad* if one of `I(q), I^A(q), I^B(q)` is `> R_*/400`, or `Sh_r(q)` fails for some `r >= R_*^(1/2)`, or `Dir(o, max(|x_q-o|/4, R_*/100))` fails for `o = o_a` or `o = o_b`. Let

    L(c) = sum over q with E_q(R^A(q),c) of R^A(q)^6  +  the same with R^B  +  sum over bad q with E_q(R'(q),c) of R'(q)^6.      (2.1)

**Lemma 2.2.** `∫ E L(c) dc <= C_b` for all large `R_*` (depending on `b_*`), all `n, a, b`; `C_b` depends on `b_*` only.

*Proof.* `J(h) <= C h^C` by Proposition 4.1 of chapter 3. We use Corollary 7.2 of chapter 1.
*First sum.* If `R^A(q) = R > 4h_b`, then `I(q)` or `I^A(q)` is `R/4`. This is decided in `B(x_q,R/2)`, and has probability `<= C exp(-c R^(1/5))` given `w` outside `B(x_q,R)`, by (1.1). So the sum contributes at most `C sum_R R^6 exp(-c R^(1/5)) (J(R^7) + R^22) + (4h_b)^6 J(4h_b)`. The second sum in the same way.
*Third sum, `R'(q) = R > 256 R_*`.* Then `I(q)` or `I~(q)` is `R/4 >= 128 R_*`. For `I~` use the last part of (1.1); the cells in `B(x_q,R/2)` satisfy its condition. The same sum over `R > 256R_*` is `<= 1`.
*Third sum, `R'(q) = R = 256 R_*`.* If `I, I^A` or `I^B` has the value `a' > R_*/400`, or if `Sh_r(q)` fails, erase the disc of radius `C(a'+R_*)` or `C(r + R_*)`: the contribution is at most the sum over `a'` or `r` of `(256R_*)^6 exp(-c r^sigma) C (r+R_*)^C`, with `r >= R_*^(1/2)`; it is `<= 1` for large `R_*`. If the event `Dir` in this definition fails, use that for given `w, t` the set of possible `c` has length `<= 4 (256R_*)^6`, by (1.2) of chapter 3: at most `R_*^C sum_q exp(-c max(|x_q-o|,R_*)^sigma) <= 1`. QED

**Lemma 2.3 (transfer).** For almost every `c` the following holds. Let `g` be a route of the old map from `o_a` to the right face, of value `<= U + b_*`, all of whose points have type A. Write `x^-` for `x - R_* e_2`. There is a set of cells `z` in (2.1), each with a fence `Phi~_z` of the *new* map of scale `R_z` (the number belonging to `z` there), such that

1. `g^-` is a route of the new map wherever it is outside these fences;
2. any part `g[x,y]` can be replaced by a route of the new map from `x'` to `y'` of cost at most `cost(g[x,y]) + sum of R_z^5`. Here `x' = x^-` if `x^-` is outside all fences, and otherwise `x'` may be any point of a certain fence which has `x^-` inside or on it; the same for `y'`. If `x = o_a`, then `x' = o_(a-R_*)`; if `y` is on the right face, so is `y'`.

*For routes from `o_b` with type B the same holds with `x^- = x`. In particular `U~ <= U + L(c)`.*

*Proof.* Type A. As in chapter 1, `g^-` agrees with the new map in the cells `q` for which all cells of `N(q)` have label A and no cell of `N(q) - R_* e_2` has label B. Let `q` be another cell visited by `g`, `x in q` a point of `g`. As `g` has type A and value `<= U + b_*`, `D(x) + V(x) <= U + h_b^6`. We look for a cell `z` whose fence surrounds `q - R_* e_2`.

**(G)** *Suppose there is a point `y'` of type B with `|y' - x^-| <= R_*/10`. Then `q` is bad.* A shortest route from `o_b` to `y'` has type B and does not meet `g`. Prolong `g` by horizontal rays to the left of `o_a` and to the right of its end. This curve divides the plane; `o_b`, and so `y'`, is above it, while points far below are below. So the vertical ray down from `y'` meets `g` in a point `x''` with `|x''_1 - x_1| <= R_*/10`, `x''_2 <= x_2 - 0.9R_*`. If `|x_q-o_a| > R_*/25` and `q` is not bad, this contradicts Lemma 2.1 with `l_0 = R_*^(1/2)`. If
`|x_q-o_a| <= R_*/25`, then `|x''-o_a| >= 0.85 R_*` and `(x''-o_a).e_1 <= 0.15 R_*`, and `Dir(o_a, R_*/100)` fails.

*Case 1: a cell of `N(q)` has label B.* It got it from a cell `q'` with a first point `y'` of type B. Let `z` be the one of `q, q'` with the larger `rho`. As in chapter 1 `x, y' in B(x_z, 2rho(z)+6)`. If `R^A(z) > R_*/100`, then `z` is bad and `E_z(R'(z),c)` holds; its fence of scale `R'(z) >= 256R_*` in the new map surrounds `q - R_* e_2`. Let `R^A(z) <= R_*/100`; then `E_z(R^A(z),c)` holds. If no cell that meets `B(x_z - R_*e_2, 4R^A(z)+2)` has label B, then by (1.2) the new map has there the fence of scale `R^A(z)`
that `w^A` has around `z`, moved down, and it surrounds `q - R_*e_2`. (The larger rings around `z` may look different in the new map. They are not needed: for a fence of scale `a` the proof of Lemma 6.1 of chapter 1 uses only `O_a` and the number of points in the disc of radius `a`, and both are decided in the disc of radius `4a`.) If there is such a cell `v`, it got its label from a cell `q''` with a first point `y''` of type B. If `rho(q'') > R_*/400`, then `q''` is bad, `E_(q'')(R'(q''),c)` holds, and its fence surrounds `q - R_*e_2`. If not, `|y'' - x^-| <= 2rho(z) + 6 + 4R^A(z) + 2 + R_*/400 + 4 <= R_*/10`, since `rho(z) <= I(z) <= R_*/400`. By (G) `q` is bad, `E_q(R'(q),c)` holds, and we take `z = q`.

*Case 2: all cells of `N(q)` have label A, but a cell `u - R_*e_2`, `u in N(q)`, has label B.* It got it from `q'`, with `y'` of type B. If `rho(q)` or `rho(q')` is `> R_*/400`, take the cell with the larger one; it is bad, and as before its fence of scale `>= 256R_*` does it. If not, `|y'-x^-| <= R_*/10`, and `q` is bad by (G).

So item 1 holds. Item 2: go along `g^-` and the fences as in the proof of Proposition 8.1 of chapter 1; each fence is used at most once and costs at most `R_z^5`. Type B: the same after a reflection, with `w^B`, points of type A near `x + R_*e_2`, and rays upwards. For the last sentence take a shortest route for `U`. QED

## 3. Tests at a place

Fix a cell `q`, `p = x_q`, at distance `>= D_*^2` from both faces. `xi = x_1 - p_1`, `eta = x_2 - p_2`. Let `h_L` be the power of 2 next to `L^(1/100)`, and `tau = eps = alpha/10`. For `r_j = 2^j >= L^(1/2)` let

    Z_j = sup | T(x,y) - |x-y| | / ( R(r_j) (1 + (|eta(x)| + |eta(y)|)/w(r_j))^tau )    over r_j <= |x-p| <= 2r_j, |x-y| <= c_0 r_j

(points of the plane and of roads), and `Z_j = infinity` if the event `N*_j` of chapter 3, Section 3, fails. For `L^(1/10) <= r_j < L^(1/2)` let `Z_j = 0` or `infinity`, according to `N*_j`. `Z_j` is decided at distances between `r_j/2` and `4r_j` from `p`.

**Lemma 3.1.** Where `N*_j` holds, `Z_j` is bounded by a variable of norm `<= C`; and `P(N*_j fails) <= e^(-c r_j)`.

*Proof.* Let `r = r_j`. Let `|x-y|` be between `u` and `2u`, `u = 2^i >= r^(alpha/2)`, and `|eta(x)|, |eta(y)| <= Y w(r)`, `Y >= 1` a power of 2. Cover by rectangles of height `c w(u)` and length `c u min(1, w(u)/(Y w(r)))`. The angle of such a chord with `e_1` has sine `<= C Y w(r)/u`; so both rectangles lie within `C w(u)` of the line through their centres. By Lemma 2.1 of chapter 2 (rectangles, reference length `u`) the supremum of the error for a pair has norm `<= C R(u)`. There are at most `(2Yr/u)^C` pairs; the maximum has norm `<= C R(u) log(2Yr/u)`. Since
`R(u) <= (u/r)^alpha R(r)`, the sum over `u` and `Y` of `(u/r)^alpha Y^(-tau) log(2Yr/u)` converges. Shorter chords have errors of norm `<= C r^(alpha/2) log r <= C R(r)`. QED

**The scales.** `k` is fixed. By Corollary 7.2 of chapter 2 at least `c log L` dyadic intervals in `[L^100, L^4000]` contain a record `s`. For each chosen record let `l = ks`, `H = kR(s)`, `W = kw(s) = (lH)^(1/2)`, `2^i <= l < 2^(i+1)`, one for each `i`; `II` is the set of the `i`, `c log L <= |II| <= C log L`, with constants independent of `k`. `R(s) >= c L^5`.

**Test at `i`** (for one field): `Z_j <= B 2^(eps|j-i|)` for all `j` with `L^(1/10) <= r_j <= C D_*`.

**Lemma 3.2.** For every `A_0` there is `B` (independent of `k`) such that for large `L` in a Poisson field at least a third of the tests fail with probability `<= L^(-A_0)`.

*Proof.* Let `N_j` be the number of `i in II` which fail at `j`. Among `u` different `i` one has `|i-j| >= (u-2)/2`. So `P(N_j >= u) <= C exp(-cB 2^(eps(u-2)/2)) + exp(-c L^(1/10))`, and `E exp(cB N_j) <= 1 + C e^(-cB)` with a small `c`, since `N_j <= C log L`. The `N_j` with `j` in one residue class modulo a constant are independent. If a third fails, the sum over one class is `>= c log L`. There are `<= C log L` values of `j`. So the probability is `<= C exp(-cB log L + C e^(-cB) log L)`. QED

**Lemma 3.3 (chords).** Let `I(q) <= h_L` and let the test at `i` hold. Let `l/2 <= r <= D_*`, `2^j <= r < 2^(j+1)`, `b_j = B 2^(eps|j-i|)`. For `x, y in M_n ∩ B(p,C_0 r)`

    | T(x,y) - |x-y| | <= C b_j^2 R(r) (1 + (|eta(x)|+|eta(y)|)/w(r))^tau.

*Proof.* As in Lemma 3.2 of chapter 3, cut the segment, or a shortest route, into pieces of length `c_0 r_d` in the ring `r_d`, a bounded number for each ring outside `B(p,L^(1/2))`, and one piece for this disc. As there, two points of `B(p,2L^(1/2))` are joined at a cost `<= C L^(1/2)`: by the rings from `L^(1/10)` on, and inside by (1.1) of chapter 3, at a cost `<= L^(1/2)`. So the error of this piece is `<= C L^(1/2) <= R(r)`. Let `Y` be the largest `|eta|` on the segment or route. For `d <= j`: `b_d <= b_j 2^(eps(j-d))`, `R(r_d) <= C 2^(-alpha(j-d)) R(r)`, `w(r) <= C 2^(0.85(j-d)) w(r_d)`. As `eps + 0.85 tau < alpha`, the errors add up to at most `C b_j R(r)(1 + Y/w(r))^tau`. For the segment `Y <= Y_0 = max(|eta(x)|,|eta(y)|)`; this is the upper
bound. The route passes a point at height `Y`, so the lengths of its chords add up to at least `|x-y| + c(Y-Y_0)^2/r`. With the upper bound, `((Y-Y_0)/w(r))^2 <= C b_j (1+Y/w(r))^tau`, hence `Y/w(r) <= C(1 + Y_0/w(r) + b_j)`. Insert this. QED

**Lemma 3.4 (alignment).** Suppose also `Sh_r(q)` for `r >= D_*/16` and `Dir(o, |p-o|/4)`. Let `g` be a route from `o` to the right face of cost `<= F(o)+b_*` through a point `z` with `|z-p| <= mu+2`. All points `x` of `g` with `-5l <= xi(x) <= -l` satisfy `|eta(x)| <= C_B w(l)`, with `C_B` independent of `k`.

*Proof.* Let `kap = 1/100`, `a_j = w(r_j)/r_j`. For a point `x` of `g` with `r = |x-z| in [l/2,D_*]`, `2^j <= r < 2^(j+1)`, let `v(x)` be the direction from the earlier to the later one of `x, z`. Let `M_1` be the supremum of `|v(x)-e_1| / ( D_*^(-kap) + 2^(2eps|j-i|) a_j )`. For `r >= D_*/2` the quotient is bounded by Lemma 2.1. For `r < D_*/2` take `y` further on the same side at distance `2r` from `z`; it exists, since both ends are far. By Lemma 3.3 the triangle `z, x, y` has excess at most `C b_j^2 R(r) (1 + ...)^tau`, and `|eta(x)|/w(r) <= C |v(x)-e_1|/a_j + 1`. By the cosine
law, since `R(r)/r = a_j^2` up to constants,

    |v(x)-v(y)| <= C B 2^(eps|j-i|) a_j [ 1 + M_1( D_*^(-kap)/a_j + 2^(2eps|j-i|) ) ]^(tau/2).

Sum over the doublings `d = j, j+1, ...` up to `D_*`. By Proposition 3.3 of chapter 2 `a_d <= C 2^(-0.15(d-j)) a_j`. So the sum is at most `C B (1+M_1)^(tau/2)` times

    2^((1+tau)eps|j-i|) a_j + 2^(eps|j-i|) a_j^(1-tau/2) D_*^(-kap tau/2)  <=  2 ( 2^(2eps|j-i|) a_j + D_*^(-kap) ).

Hence `M_1 <= C + C B (1+M_1)^(tau/2)`, and `M_1 <= C_B`. As `D_*^(-kap) <= L^(-10000) <= w(l)/l`, all these angles are small, a point with `-5l <= xi <= -l` has distance between `l/2` and `6l` from `z`, and `|eta(x)| <= C_B w(l)`. QED

*Small errors.* By Proposition 3.3 of chapter 2 `R(l) <= C k^(beta-1) H`, so `w(l)/W = (R(l)/H)^(1/2) -> 0` for `k -> infinity`. If a field passes the test at `i` (and its irregularity at `q` is `<= h_L`), then by Lemma 3.3

    | T(x,y) - |x-y| | <= delta_k H     for x, y in B(p,Cl), |eta(x)|, |eta(y)| <= CW,      delta_k -> 0,                  (3.1)

for fixed `B`, uniformly in large `L`. In Lemma 3.4, `|eta(x)| <= delta_k W`.

## 4. The gain

**The rectangle.** For `i in II` let `X = X_i = { -3l-2 <= xi <= -2l+2, lam W/2 <= eta <= 3 lam W/2 }`, `h_2` the power of 2 next to `L^(1/2)`, `X^` its closed `h_2`-neighbourhood. (`h_2` must be small against `H >= c k L^5`; a power of `l` would not do, since only `R(s) >= c s^(1/20)` is known.) Consider for the field `w^A` the test

**(4.1)** *all squares of side `h_2/400` of a grid which meet `{h_2/10 <= dist(x,X) <= 9h_2/10}` are good; and if the points of `w^A` in the cells inside `X` are replaced by new ones, then with conditional probability `>= p_1^k/2` the resulting map contains a route of cost `<= l - g_0 H` from a point within `C s^(alpha/2)` of `u_-` to one within `C s^(alpha/2)` of `u_+`, the centres of the left and right side of `X`, and any two of its points within `10 gamma H` of `u_-`, or within `10 gamma H` of `u_+`, are joined at a cost `<= K_2(|x-y| + s^(alpha/2))`.*

As in Lemma 3.1 of chapter 3 (with `k` fast crossings in a row; now `k` is fixed), (4.1) fails with probability `<= exp(-L^c)` in a Poisson field.

**The switch.** Let `P` and `Q` be the shortest routes for `F(a)` and `F(b)`, `Delta = F(a)-F(b)`, `b_* = M + 1`, and

    Delta + M < c < Delta + M + 1.                                                                                         (4.2)

Then `U = F(a)`, and `Q` has value `F(b)+c <= U + b_*`. Suppose that `o_b` has type B and that `Q` contains a point of type A. Along `Q` the function `A - B` does not increase. So for almost every `c` there is a point `z` of `Q` such that `Q` has type B before `z` and type A right after it. Let `z'` be a point of `Q` after `z`, at a cost `<= 1` from it, of type A. Let `P_*` be a shortest route from `o_a` to `z'`, followed by `Q` from `z'` on. It has type A and value `A(z') + V(z') <= F(b) + c <= U + b_*`.

Let `q` be the cell of `z`, and `p = x_q`. We call `z` *good at `i`* if: `q` has distance `>= D_*^2` from both faces; `I(q), I^A(q) <= h_L`; `Sh_r(q)` for all `r >= D_*/16`, and `Dir(o, |p-o|/4)` for both sources; for all cells `q'` in `B(p,6l)` the number `rho(q')` is `<= h_2/8`, for `w` and for `w^A`; the test at `i` holds for `w` and for `w^A`, and (4.1) holds. `P_*` and `Q` pass within `mu+2` of `p`, so Lemmas 2.1 and 3.4 apply to both (with `o_a` and `o_b`).

**Lemma 4.1 (gain).** `gamma, lam, k` can be chosen, then `L` large, with the following property. Let `z` be good at `i`. Replace the contents `t(v)`, `v + R_*e_2 ⊂ X_i`, by new independent ones. With conditional probability `>= p_1^k/2`, given `w` and the old `t`,

    U~ <= U + L(c) - g_0 H_i/2,       where U~ and L(c) belong to the new t.

*Proof.* **Labels.** By (5.2) of chapter 1, `rho(q') <= C max(h_L, |x_(q')-p|^(1/10))` for all cells.

(a) *No cell inside `X` has label A.* We show that all points `x` of `M_n` in `X^` have type B; the label of a cell in `X` comes from a point in a cell `q'` within `rho(q') + 2` of it; by (5.2) `q'` is in `B(p,6l)`, so `rho(q') <= h_2/8`, and the point is in `X^`. `Q` crosses the vertical line through `x` before `z`, at a point `y` with `|eta(y)| <= delta_k W` (Lemmas 2.1 and 3.4), and `D(y) <= D(z) - 3ml/2`. By (3.1) `d(x,y) <= CW = o(l)`, so `D(x) <= D(z) - ml`. Suppose `A(x) <= B(x)+c`, and take a shortest route `f` from `o_a` to `x`. On it `A <= B+c`, so it does not meet `Q` before `z`. After `z`, `D >= U - V >= D(z) - b_*` on `Q`, but `D = A <= D(z) - ml`
on `f`. So `f` does not meet `Q`. Prolong `Q` horizontally to both sides. `o_a` is below this curve. The vertical ray up from `x` does not meet `Q`, since on `Q` in this range of `xi` only heights `<= delta_k W < lam W/2 - h_2` occur; so `x` is above it. Contradiction.

(b) *No cell that meets `B(p - R_*e_2, R_*^(1/4))` has label B.* Its label comes from a point within `R_*^(1/2)` of `p - R_*e_2`, by the bound on `rho`. Let `x` be such a point and suppose `B(x)+c <= A(x)`. A shortest route from `o_b` to `x` does not meet `P_*`; so `x` is above `P_*`, and the vertical ray down from `x` meets `P_*` in a point `y` with `|y_1-z'_1| <= 2R_*^(1/2)`, `z'_2 - y_2 >= R_*/2`. This contradicts Lemma 2.1.

By (b) and (1.2), in `B(p, D_*)` the new map, moved up by `R_*`, is the cut map of `w^A` (all look-out radii of `w^A` there are `<= D_*`, and `R_*^(1/4) >= D_*^2`). By (a) the new contents `t(v)` are the points of `w^A` in the cells inside `X`. So the replacement is that of (4.1). It does not change the map of `w^A` outside `X^`. Suppose it has the properties in (4.1).

**Large fences.** Let `R_z` belong to the cells in Lemma 2.3 for `P_*`, with the new `t`. If one of them is `>= H^(1/2)`, then `U~ <= U + b_* + sum R_z^5 <= U + b_* + L(c) - H`, since `R_z^6 - R_z^5 >= H` for this cell. This is enough. So let all be `< H^(1/2)`. (In particular none of these cells is bad.)

**Connections.** Let `x_-` be the last point of `P_*` with `xi = -4l` before `z'`, and `x_+` the next one with `xi = -l`. By Lemma 3.4 `|eta(x_-)|, |eta(x_+)| <= delta_k W`. Use Lemma 2.3 for the parts of `P_*` from `o_a` to `x_-` and from `x_+` to the end. The end `x'_-` of the first one, moved up by `R_*`, is within `4H^(1/2)` of `x_-`, and it is a point of the map of `w^A`; the same for `x'_+`. Let `v_-, v_+` be points of this map within `h_2` of `u_- - gamma H e_1`, `u_+ + gamma H e_1`. In the map of `w^A` before the replacement connect `x'_-` with
`v_-` and `v_+` with `x'_+` by shortest routes. As `W^2/l = H`, by (3.1) each costs at most

    l - gamma H + C lam^2 H + 2 delta_k H + C H^(1/2).

A route from `x'_-` that comes to `X^` costs at least `l - 2h_2 - 2 delta_k H - C H^(1/2)`. If `gamma > 2C lam^2 + 8 delta_k` and `L` is large, the connections do not come to `X^`, and they are still there after the replacement.

**Sum.** Join `v_-` to the crossing of `X` and the crossing to `v_+`, at a cost `<= 2K_2 gamma H` each. In the old map the part of `P_*` from `x_-` to `x_+` costs at least `3l - delta_k H` by (3.1). So

    U~ <= U + b_* + 2 sum R_z^5 - 3l + delta_k H + 2(l - gamma H + C lam^2 H + 2 delta_k H + C H^(1/2)) + 4K_2 gamma H + l - g_0 H
       <= U + L(c) - g_0 H + (4K_2 gamma + 2C lam^2 + 5 delta_k) H + b_* + C H^(1/2).

Choose `gamma <= g_0/(40K_2)`, then `lam`, then `k` (also with `k lam >= 4B_1 + 4`, so that the crossings fit), then `L`. QED

## 5. The two routes meet

**Lemma 5.1.** Let `n` run through records, `Q_n = R(n)`, `W_n = w(n)`. On a subsequence `(F([x W_n]) - n)/Q_n` converges in law, locally uniformly in `x`, to a continuous stationary process `Phi`, and `Phi(0)` is not constant.

*Proof.* Take a subsequence as in Lemma 3.1 of chapter 2, and `Phi(x) = min_y D_(0,1)(x,y)`. For bounded `x` the shortest routes end in `|x_2| <= HW_n` outside a small event: the proof of Lemma 6.2 of chapter 2 treats all starting points in an interval of length `W_n` at once, because Lemma 2.1 there does. By Lemma 5.1 of chapter 2, outside an event of probability `C exp(-c n^sigma)`, for all integers `j` in question: `F(j)` is at most the free cost from `(0,j)` to any point `(n,y)` with `|y| <= HW_n`, plus `C n^(alpha/2)`; and at least the smallest of these costs minus `C n^(alpha/2)`, since a shortest route is free from its last point `z_0` on the left face on, and
`|z_0 - o_j| <= n^(alpha/2)`. (The free routes to `(n,y)` are tilted against `e_1` by an angle `<= C H W_n/n`, which tends to 0. Lemma 5.1 there, used in their own direction, says that seen from an end they stay within an angle of 60 degrees of it; so they lie in `S` except near their ends.) So the limit is as stated. It is continuous, since `D_(0,1)(x,y) - (x-y)^2/2` grows only logarithmically. By Corollary 5.2 and Lemma 6.2 of chapter 2, `E Phi(0) >= 0` and `P(Phi(0) <= -c_1/2) >= p_1/2`. QED

Fix the subsequence, and a point `u` where the law of `Phi(0)` has no atom and `p_2 = P(Phi(0) <= u) in (0,1)`. As `Phi` is continuous, `P(Phi(0) <= u, Phi(x) <= u) -> p_2 > p_2^2` for `x -> 0`. So there are `delta_0, c_2 > 0` such that for large `n` in the subsequence and all integers `a, b` with `delta_0 W_n <= b-a <= 2 delta_0 W_n`

    P( F(a) <= n + uQ_n and F(b) <= n + uQ_n ) >= p_2^2 + c_2.                                                               (5.1)

**Lemma 5.2 (meeting).** There is `M`, depending on `c_2` only, such that for every fixed `d_0` and all large `n` in the subsequence, for these `a, b`: with probability `>= c_2/4` there is a point `y` of `Q` before its first visit to the line `x_1 = n - d_0`, with `A(y) - d(o_b,y) <= Delta + M`.

*Proof.* *Disjoint routes.* For a set `Y` of cells let `G_(a,Y)` be the event that there is a route from `o_a` to the line `x_1 = n-d_0`, of cost `<= n + uQ_n`, with `N(q') ⊂ Y` for all cells `q'` which it visits. By Lemma 2.1 of chapter 1 it is decided by `w` in `Y`. Suppose `F(a), F(b) <= n+uQ_n`, and let `Y_P` be the union of the `N(q')` for the cells which `P` visits before the line, `Y_Q` in the same way. If they are disjoint, `G_(a,Y_P)` and `G_(b,Y_Q)` occur. By Reimer's inequality the probability that `G_(a,Y)` and
`G_(b,Y')` occur for some disjoint `Y, Y'` is at most the product of the probabilities that there is a route from `o_a`, and one from `o_b`, to the line with cost `<= n+uQ_n`. (The inequality is for finite products of finite spaces. Outside a small event only cells in a fixed box matter. There are finitely many `Y`; approximate each `G_(a,Y)` by an event that depends on a finite partition of the contents of each cell in `Y`, apply the inequality, and let the error go to 0. See also Arratia, Garibaldi and Hales, arXiv:1508.05337.) From the
line to the right face one needs at most `C(d_0 + log^C n) = o(Q_n)`, outside a small event. So the product is `<= p_2^2 + o(1)`. With (5.1): with probability `>= c_2/2` some cells `q` of `P` and `q'` of `Q`, before the line, have `N(q) ∩ N(q')` not empty.

*A place where they are near.* Let `x in q` be a point of `P`, `y in q'` a point of `Q`, and `z` the one of `q, q'` with the larger `rho`; `x, y in B(x_z, 2rho(z)+6)`. Let `g(v) = A(v) - d(o_b,v)`. As `F(a) = A(x) + V(x)` and `F(b) <= d(o_b,x) + V(x)`, `g(x) <= Delta`. In the same way `g(y) >= Delta`. If `g(y) <= Delta + 1`, we are done, if `M >= 1`. Let `g(y) > Delta + 1`. Then for every `c` with `Delta < c < Delta+1` the point `x` has type A and `y` has type B, and `D(x) + V(x) = F(a) = U`. So **`E_z(4I(z),c)` holds for all `c` in an interval of length 1.** If
`4I(z) <= h`, then `g(y) <= g(x) + 2d(x,y) <= Delta + h^5`. So if `h^5 <= M`, either we are done or `4I(z) > h`. By Corollary 7.2 of chapter 1 the last case has probability at most

    ∫ sum_z P( E_z(4I(z),c), 4I(z) > h ) dc <= C sum over R > h of exp(-c R^(1/5)) (J(R^7) + R^22) <= c_2/4,

if `h` is large. Let `M = h^5`. QED

## 6. Records

Let `C_n(r) = E(F(a)-F(a+r))^2/2`.

**Proposition 6.1.** Let `b_* = M+1`. For suitable fixed `L, R_*`, and for large `n` in the subsequence, `C_n(r+R_*) - C_n(r) >= 1` for all integers `r in [delta_0 W_n, 2 delta_0 W_n]`.

*Proof.* Let `b = a + r`, `d_0 = D_*^2 + 2`, and let `c` be as in (4.2). By (6.1) of chapter 1 `A(o_b) >= mr`, and `Delta = O(Q_n) = o(r)` in probability; so `o_b` has type B, outside an event of probability `o(1)`. With probability `>= c_2/4`, by Lemma 5.2, `Q` has a point `y` before the line `x_1 = n-d_0` with `A(y) <= d(o_b,y) + Delta + M < d(o_b,y) + c`, of type A. So there is a switch `z`, at distance `>= D_*^2+1` from the right face. It has distance `>= 2D_*^2` from the left face, outside an event of probability `o(1)`: one of `|z-o_a|, |z-o_b|` is `>= r/3`; apply Lemma 5.1 of chapter 2 with
`R_0 = r/4` to `P_*` or to `Q`.

At the switch `D(z)+V(z) <= U + b_*`, and both types occur near `z`. So `E_q(max(4I(q),h_L),c)` holds for its cell `q`, if `L` is large. We show that the integral over `c` of the expected number of cells `q` with `E_q(max(4I(q),h_L),c)`, at distance `>= D_*^2` from both faces, which are not good at any `i in II`, tends to 0 for `L -> infinity`, uniformly in `R_* >= D_*^8`, `n, a, b`:

* `I(q)` or `I^A(q)` is `> h_L/4`: by Corollary 7.2 of chapter 1 and (1.1), at most `C sum over R >= h_L of exp(-c R^(1/5)) R^C`.
* `Sh_r(q)` fails for some `r >= D_*/16`: at most `sum_r exp(-c r^sigma) (C r)^C`.
* `Dir(o,|x_q-o|/4)` fails: `|x_q-o| >= D_*^2`; for given `w` the `c` lie in a set of length `<= 4h_L^6`; so at most `C h_L^6 sum_q exp(-c|x_q-o|^sigma)`.
* A third of the tests fails for `w` or for `w^A`: these are decided by the field in `B(p,CD_*)`; by (1.1) and Lemma 3.2 at most `C L^(-A_0) D_*^C`; choose `A_0`, and then `B`, so that this is `<= 1/L`. (4.1) or the bound for `rho` in `B(p,6l)` fails for some `i`: `|II| exp(-L^c) D_*^C`.

So `∫ P(there is a switch, good at some i) dc >= c_2/8` over the window (4.2), of length 1, if `L` and then `n` are large. (The window depends on `w`; integrate for each `w`.)

`Z(c) = U + L(c) - U~ >= 0` by Lemma 2.3. For one `i`, replacing the contents in Lemma 4.1 at the switch does not change the joint law of `(w,t)`, because the switch, the labels and the set of cells depend on `w` only. (If there is no switch, replace nothing.) So

    ∫ E Z(c) dc >= (p_1^k/2) (g_0 H_i/2) ∫ P(good at i) dc   for each i,   and summing over i,   ∫ E Z(c) dc >= c p_1^k g_0 c_2 min_i H_i / |II| >= c(k) L^5/log L.

As in Proposition 8.1 of chapter 1, over `|c| <= K(r+R_*+2)`,

    C_n(r) - C_n(r+R_*) = ∫ (E U~ - E U) dc = ∫ E L(c) dc - ∫ E Z(c) dc <= C_b - c(k) L^5/log L,

and `C_b` depends on `b_*` only. Choose `L` so large that the right side is `<= -1`, then `R_*`. QED

**Theorem 6.2.** `q(n) >= c n^(1/3)` for all large records `n`.

*Proof.* Otherwise take records with `q(n)/n^(1/3) -> 0`, and a subsequence as in Lemma 5.1. Summing Proposition 6.1 over steps of length `R_*`, `C_n(r) >= delta_0 W_n/R_* - 1` for some `r`. By Lemma 6.2 of chapter 2, `C_n(r) <= C E(F(0)-n)^2 <= C q(n)^2`. So `q(n)^2 >= c W_n = c (n q(n))^(1/2)` and `q(n) >= c n^(1/3)` along the subsequence. Contradiction. QED

**Theorem 6.3.** `sd(T_n) >= c n^(1/3)` for all large real `n`.

*Proof.* *Records are dense.* Let `s < N` be two consecutive records. `R(t) t^(-alpha)` is constant for `s <= t < N`, and at `N` it is at most `C` times larger, by Proposition 3.3 of chapter 2. So `c N^(1/3) <= R(N) <= C R(s)(N/s)^alpha <= C s^(1/3) (N/s)^alpha`, and `N <= C s`.

Let `eps_0` be small. Choose a record `s` between `c eps_0 n` and `eps_0 n`, and `j = [n/s] - 1`. With probability `>= p_1^j` the `j` rectangles of Lemma 6.1 of chapter 2 along the axis have certified routes, each with a saving `c_1 R(s) >= c s^(1/3)`. The rest, of length `n' = n - js in [s,2s)`: by Lemma 5.1 of chapter 2, outside a small event the shortest free route from `(js,0)` to `n e_1` contains a part which is certified in `[js, infinity) x R` and begins within `s^(alpha/2)` of `(js,0)`; by Theorem 5.1 of chapter 3, with probability `>= 1/2` it costs at most
`n' + C s^(1/3)`. This depends on the points in `x_1 > js` only, so it is independent of the rectangles. The joints cost `C s^(alpha/2)` each, outside a small event. So with probability `>= c(eps_0) > 0`

    T_n <= n - c j s^(1/3) + C s^(1/3) + C j s^(alpha/2) <= n - ( c eps_0^(-2/3) - C eps_0^(1/3) ) n^(1/3) + o(n^(1/3)).

Choose `eps_0` so that the bracket is positive. As `E T_n >= n`, the claim follows. QED

## 7. The wandering from below

**Theorem 7.1.** `P( T_r <= delta r^(2/3) ) -> 0` for `delta -> 0`, uniformly in large `r`. (`T_r` is the wandering; costs are called `X_r` here.)

*Proof.* Suppose there are `p > 0`, `r_i -> infinity`, `delta_i -> 0` with `P(T_(r_i) <= delta_i r_i^(2/3)) >= p`. By Theorem 5.1 of chapter 3, Lemmas 2.1 and 2.2 of chapter 2 hold with `alpha = 1/3`, `A_L = C L^(1/3)`. So the compactness in Lemma 3.1 of chapter 2 holds for the fields

    D_(u,v)(x,y) = lim ( X( (ur, x r^(2/3)), (vr, y r^(2/3)) ) - (v-u) r ) / r^(1/3)

along a subsequence of `r = r_i`, with items 1 and 2 there, except for the last sentence of item 2, which needs records. (That proof uses `q(s) <= Q_s` only.) Let `k` be a positive integer. If `T_r <= delta_i r^(2/3)`, the shortest route crosses the lines `x_1 = jr/k` first at heights `<= delta_i r^(2/3)`, and `X_r` is the sum of the costs between these points, up to local errors. The limits are continuous in `x, y`. So with probability `>= p`

    D_(0,1)(0,0) = S_k := sum over j = 1, ..., k of D_((j-1)/k, j/k)(0,0).                                                      (7.1)

The `k` terms are independent with the same law. It is the limit of the law of `(X_(r/k) - r/k)/r^(1/3)`. By Theorem 6.3 and the bounded exponential moments each term has standard deviation between `c k^(-1/3)` and `C k^(-1/3)`, and a third absolute central moment `<= C/k`. So `S_k` has variance `>= c k^(1/3)`, and by the theorem of Berry and Esseen, for every `K`,

    P( |S_k| <= K ) <= C K k^(-1/6) + C k^(-1/2).

Choose `K` with `P(|D_(0,1)(0,0)| > K) <= p/2`; this does not depend on `k`. By (7.1), `p <= p/2 + C K k^(-1/6) + C k^(-1/2)` for all `k`. For large `k` this is false. QED

In words: a route that stays close to the line would be a chain of `k` independent pieces. Their sum would vary by `k^(1/2) (r/k)^(1/3) = k^(1/6) r^(1/3)`, more than the length does.

**Proof of the Main Theorem.** `mu > 1` is Lemma 7.0 of chapter 2. `D_r = mu T(0, r e_1)`. Corollary 5.2 of chapter 3 gives the upper bounds, Theorem 6.3 the lower bound for the standard deviation, and Theorem 7.1 the lower bound for the wandering. QED
