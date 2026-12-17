---
rg: 2
id: planar-road-nets-have-exponents-one-third-two-thirds-proof
kind: route
title: "Moving one of two sources far away costs a small power of the logarithm and gains a larger one at some scale; cutting into pieces gives all lengths, and two parallel strips give the wandering"
target: planar-road-nets-have-exponents-one-third-two-thirds
requires: [planar-road-nets-fluctuate-at-most-by-cube-root, planar-passage-times-fluctuate-at-most-by-cube-root, planar-passage-times-fluctuate-at-least-by-cube-root]
---

**Theorem 3.** For the networks of Theorem 2 there is `C` such that for all large `r`

    r^(1/3) (log r)^(-C) <= sd(D_r) <= r^(1/3) (log r)^C ,

and with probability at least `1 - C/r` the largest distance `T_r` of a shortest route from the segment satisfies

    r^(2/3) (log r)^(-C) <= T_r <= r^(2/3) (log r)^C .

So the exponents are `1/3` and `2/3`. The upper bounds are Theorem 2.

**Sources.** [sep] = [`separating.tex`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/research/archive/20261213T021053Z/separating.tex) in the repository FPP-fluctuations, 13 December 2026: a lower bound `n^(2/3)` for the variance, for bounded densities of unit range. It is a draft **without a Lean proof**. "Part 2" is `planar-road-nets-fluctuate-at-most-by-cube-root` with its proof, and "Part 1" is `proximity-network-routes-are-at-most-linear` with its proof. Section A below carries its Sections 1 to 6 over to networks; the plan and all main ideas there are theirs.
Section B replaces its last section and adds the wandering; these arguments were written here. That independent parallel routes force wandering is an old idea (Licea, Newman and Piza 1996).

Notation of Part 2: `lam = (log n)^2`, `h_0 = lam^8`, `Good`, `d`, `V`, `F`, `J`, [slab], [negative] and so on. `mu = 1`. "Up to `Good`" means an error `<= 1/n`.

---

# A. Records ([sep], Sections 1 to 6)

**Proposition A.** There is `C` with `q(n) >= n^(1/3) (log n)^(-C)` for all large records `n`.

## A0. Constants

In [sep] a large number `L` is fixed and then `n -> infinity`. Here `L` grows with `n`. Choose in this order: `C_10` (loss, A2), then `A_0, B` and `k` (constants, as in [sep]), then `C_11`, and put

    L = lam^(C_11),   D_* = first power of 2 above L^(1000000),   R_* = an integer >= D_*^2, R_* <= 2 D_*^2,   d_0 = C_13 D_*^2,   C_13 = 2K/m + 4 .

All are powers of `log n`. Condition (S) is not needed, since Part 2 gives [polylower] from `mu > 1`. Records `s` in `[L^100, L^4000]`, `l = ks`, `H = kR(s)`, `w = k w(s)`, and the index set `I` with `c log L <= #I <= C log L` as there. Note `R(s) >= c s^(1/20) >= c L^5`.

## A1. Erasing and coarse directions

*[erase]* As there, for every radius `d_1` of the erased ball and allowances `h_0 <= h <= d_1`. Old and new field are `Good` up to an error `n^C exp(-c (log n)^2)`. The two witnesses are followed back as in Part 2, Section 4.
*[rough]* As there, from [shape] and [direction]; "regular at `p` above `l`" is decided with the local version, and each radius `r` fails with probability `<= C exp(-c r^sigma)`. It is used only for `l >= R_*^(1/2)` or `l = D_*/2`. There tolerances `C lam^8` in the cost and distances `C lam` from `p` are smaller than `r^0.9`, so they do no harm.

## A2. The loss

Move `a` to `a - R_*`. Exploration as in Lemma 3.1. Squares with label `A` are sent to their translates by `-R_* e_2`, those with label `B` stay; a used place is not used again; free places are filled with new independent squares, `sigma_J` for the place `J - R_* e_2`. The field `w^A` on the old coordinates keeps the `A`-squares and has `sigma_J` in the `B`-squares; it is a Poisson process, also conditionally on the old points outside a finite set of squares, as in [sep].

**Lemma A2 ([loss]).** Let `b_* = lam^8 + 1` and `b - a >= lam^20`. There is `L(c) >= 0`, a function of the old field, with `∫ E L(c) dc <= lam^(C_10)`, where `C_10` **does not depend on `C_11`**, such that a route of one strict type with total time `<= U + b_*`, made of at most two shortest pieces, can be transferred at an additional cost `<= L(c)`, also portion by portion.

*Proof.* Use jumps as in Lemma 3.1, on each portion for itself. A vertex `x` of a route of type `A` is copied if all squares within `3 lam` have label `A` and no place within `3 lam` of `x - R_* e_2` was used by a `B`-square. Let `L(c)` be `C lam^7` times the number of labels `p` of vertices that are not copied, counted over all routes in question (at most those labels which satisfy one of the two conditions below).

1. *A square of the other label within `3 lam`.* Then `E_p(C lam^8, c)` holds. By `J(h) <= C h^C` these labels cost at most a power of `lam` with an exponent that does not depend on `R_*`. The squares labelled at the start are excluded as in the proof of Lemma 3.1 of Part 2: a route from the lower source does not come near the upper one, nor near the point `R_*` above it (for type `B`: the point `R_*` below the lower one), up to a probability smaller than all powers of `n`. The routes here have the tolerance `b_*`, so use [direction] with `R_0 = (b-a)/2 >= lam^20/2`, where tolerances up to `R_0^(1/2)` are allowed. As there, only `|c| <= K(b-a) + C R_* + 2 lam^6` matters; for other `c` put `L(c) = 0`, since then `E U~ = E U`.
2. *A place below was used by a `B`-square.* Then there is a vertex `v` of type `B` within `5 lam` of `x - R_* e_2`. **Claim: the label `p` of `x` is not regular above `R_*^(1/2)`.** In [sep] this is seen from the ray down from `v`, because routes end on the right face. Here a route ends at a vertex `t` at distance `<= lam` before the face, and a prefix can pass between `t` and the face. (One of the readers found this case and the way to treat it.)
   Let `Gamma` consist of the segment from `(0,a)` to its nearest vertex, the route, and the horizontal segment from `t` to the face. It cuts the strip into an upper and a lower part. The prefix of `v` starts in the upper part, has no common vertex with the route, and does not cross the first segment (Lemma 2.2).
   * *The prefix does not cross the segment at `t`.* Then `v` is in the upper part, and the vertical ray down from `v` meets `Gamma`. So the route has a vertex whose first coordinate differs from that of `x` by `<= C lam`, and which is lower than `x` by at least `R_* - C lam`; if the ray meets one of the two segments, take the first vertex or `t`. This contradicts [rough] if `p` is regular.
   * *It does.* Then the prefix has a vertex `y` with `|y-t| <= 2 lam` and `y_1 >= n - 2 lam`. As `V(y) <= C lam^6`, `c + d((0,b),y) >= U - C lam^6`. The route has total time `<= U + b_*`, so `U + b_* >= A(x) + m|x-t|`. Hence `D(v) = c + d((0,b),y) + d(y,v) >= A(x) + m|x-t| + m|y-v| - C lam^8`. On the other side `D(v) <= A(x) + d(x,v) <= A(x) + C R_*`. So `|x-t| + |y-v| <= C R_*`.
     * If `|y-v| < R_*/2`, then `t` is lower than `x` by at least `R_*/2 - C lam`, and `|t_1 - x_1| <= R_*/2 + C lam`. So the direction from `x` to the later point `t` of the route makes an angle `>= pi/4 - o(1)` with `e_1`, against [rough] if `p` is regular.
     * If `|y-v| >= R_*/2`, suppose that `p` is regular above `R_*^(1/2)`. Go back along the prefix from `y` to its source and take the first points `y_k` at distance `2^k |y-v|` from `v`, and at the end the source. `y_k` lies on a shortest route from `v` to `y_(k+1)`, so by the strip estimates the triangle `v, y_k, y_(k+1)` has excess `<= C r^0.96` with `r = 2^k |y-v|`, and the directions from `v` to `y_k` and to `y_(k+1)` differ by `<= C r^(-0.02)`. In sum the direction from `v` to `y` is within `C R_*^(-0.02)` of the direction from `v` to `(0,b)`.
       The latter is nearly `-e_1`: `c + d((0,b),y) <= D(v) <= A(x) + C R_* <= U + C R_* <= c + F(b) + C R_*`, and by the strip estimates at a multiple of `n` this gives `|y - (0,b)| <= n + C n^0.96`; since `y_1 >= n - 2 lam`, `|y_2 - b| <= C n^0.98`, and `|v-y| <= C R_*`. But `y_1 >= v_1 - 2 lam` and `|y-v| >= R_*/2`; contradiction.

   So `p` fails at some dyadic radius `r >= R_*^(1/2)`, and it is a contact at allowance `C R_*`, since `x` has type `A` and `v` type `B`. By [erase] with radius `C(r + R_*)` the cost is at most `sum over dyadic r >= R_*^(1/2) of C (r + R_*)^C exp(-c r^sigma) <= 1`.

For type `B` the same after a reflection, with the ray upwards; `U <= A(y) + V(y)` is used instead of `U <= c + d((0,b),y) + V(y)`. QED

## A3. Many scales

`Z_j` as in [sep], with the weight `(1 + (|eta(x)| + |eta(y)|)/w(r_j))^tau` and `tau = eps = rho/10`, but **only for radii `r_j >= lam^8`**, and with the local version at scale `c r_j`; if this fails put `Z_j = infinity`, probability `<= exp(-c lam^8)`.

* *[ann]* `‖Z_j‖ <= C` apart from this event. As there; for chords of length `u` the maximum over `(2Jr/u)^C` pairs of rectangles has norm `<= C R(u) log(2Jr/u)`. Chords shorter than 1 have an error with exponential tail, whose maximum has norm `<= C log r <= C R(r)`.
* *[test], [failure]* As there: `Z_j <= B 2^(eps |j-i|)`. For every `A_0` one can take `B` so large that at least a third of the indices fail with probability `<= L^(-A_0)`. With `A_0` larger than the exponent of `D_*` in [erase], measured in powers of `L`, the contacts without an index that passes in both fields `w` and `w^A` contribute `o(1)`, at allowance `C lam^8 <= D_*`.
* *[chords]* As there **for radii `r >= l/2`**. The part of a path inside the disc of radius `lam^8` counts as one piece; its error `C lam^8` is `<= R(r)`, since `R(r) >= c L^5`.
* *[align]* As there. It uses [chords] for `l/2 <= r <= D_*` only.

## A4. The gain

`P, Q` are shortest routes for `F(a), F(b)`, `a < b`, and `Delta = F(a) - F(b)`. Let `Delta + lam^8 < c < Delta + lam^8 + 1`. Then `U = F(a)`. Suppose `(0,b)*` has type `B` and `Q` contains a vertex of type `A`. Along `Q` the difference `A - B` does not increase; so there are neighbours `z, z'` on `Q` with type `B` up to `z` and type `A` from `z'` on. The route `P_*` which goes to `z'` as a shortest route of type `A` and then follows `Q` is of type `A`, with total time `< F(b) + c <= U + b_*`. The label `p` of `z` satisfies `E_p(C lam^8, c)`.

**Lemma A4 ([saver]).** Let `p` have distance `>= D_*^2` from the left face and `>= (C_13 - 1) D_*^2` from the right face, be regular above `D_*/2`, and pass the tests in both fields at an index `i`. If certain unused places, determined by `p` and `i`, are filled again independently, then with conditional probability `>= p_1^k/2`, apart from fields which are not `Good`,

    U~ <= U + L(c) - gH/2 .

*Proof.* As in [sep]; the points where networks differ:

* *The rectangle* `-3l <= xi <= -2l`, `theta w/2 <= eta <= 3 theta w/2` lies above `Q`. All vertices within `10 lam` of it have type `B`: a shortest prefix of type `A` to such a vertex cannot have a common vertex with the part of `Q` before `z` (types), nor with the part after `z` (there `D >= D(z) - b_*`, while near the rectangle `D <= D(z) - ml/2`); and it does not pass between the last vertex `t` of `Q` and the right face, since a vertex `y` of it within `2 lam` of `t` would have `D(y) >= U - C lam^6 > D(z)`. So it stays below `Q`, while by [align] the vertical ray up from the rectangle does not meet `Q`.
  *All vertices `u` in the disc `B(p, C_1 l)` moved down by `R_*` have type `A`.* Otherwise the prefix of `u` has type `B` and no common vertex with `P_*`. By [rough] the vertical ray down from `u` does not meet `P_*`, so `u` lies below it, and the prefix must pass between the last vertex `t` of `P_*` and the right face. Let `y` be its vertex within `2 lam` of `t`, and `X` the distance of `z'` from the right face. As in Lemma A2, `D(u) >= U - C lam^6 + m|y-u| >= A(z') + 2mX - C l - C lam^8`, but `D(u) <= A(z') + K R_* + C l + lam^6`. So `X <= (K/m) D_*^2 (1 + o(1))`, against the assumption on `p`.
* So in this disc the new field, moved up by `R_*`, is `w^A`, and the places belonging to the rectangle were free.
* *Connections in `w^A`* from `P_*` at `xi = -4l` to the left end of the rectangle and from its right end to `P_*` at `xi = -l`: as there. Their cost excludes that they come within `10 lam` of the rectangle, so they are not changed by new points in it.
* *Crossing.* `k` crossings from [slab] in a row, joined at cost `(log s)^C`. `k` is fixed and `s -> infinity`, so the joints fail with probability `o(1)`. The ends are joined to the connections at cost `C gamma H + lam^6`.
* `lam^8` and `b_*` are `o(H)`, because `H >= c L^5`. QED

## A5. Two routes meet

**Lemma A5 ([meet]).** Along a subsequence of any sequence of records `n` there are `delta_0, p_0 > 0` such that for `b - a` in `[delta_0 W, 2 delta_0 W]`, `W = w(n)`, the routes `P, Q` come within `10 lam` of each other before distance `d_0 = C_13 D_*^2` from the right face, with probability `>= p_0`.

*Proof.* As there. By [flat], [negative] and the modulus in [arr] the normalized costs have non-constant limits that are continuous in `a`; so there are `a_n = n + u R(n)`, `p_2` in `(0,1)` and `c_2 > 0` with `P(F(a) <= a_n, F(b) <= a_n) >= p_2^2 + c_2`. If the two routes up to distance `d_0` from the right face stay `10 lam` apart, they are witnesses of two events which are decided by disjoint sets of unit squares: a path in the strip graph with edges of length `<= lam` is decided by the
squares within `2 lam` of it. By the inequality of van den Berg, Kesten and Reimer this has probability at most the product of the probabilities that there is such a path from one source. Each of these paths can be completed at cost `<= K d_0 + lam^6 = o(R(n))`. (In [sep] `d_0` is fixed. Here it is a power of `log n`, which is enough, because `R(n) >= n^rho`.) So the product is `<= p_2^2 + o(1)`.
Reimer's theorem for finite product spaces is enough, as in [sep]. For given `n, a, b` only a finite box of unit squares matters. For a set `U` of squares in it let `G_(a,U)` be the event that the points in `U` alone show that there is such a path from `(0,a)*`; in the same way `G_(b,U')`. Approximate these finitely many events in probability by events that depend only on finite partitions of the coordinates in `U` and in `U'`. For the approximations the finite theorem bounds the probability of the union of `G_(a,U) ∩ G_(b,U')` over disjoint `U, U'` by the product of the probabilities of the two unions. Let the errors go to 0. QED

## A6. The increment

Let `C_n(r) = (1/2) E (F(a) - F(a+r))^2`. **Claim:** `C_n(r + R_*) - C_n(r) >= 1` for `r` in `[delta_0 W, 2 delta_0 W]` along the subsequence.

*Proof.* If a vertex `y` of `Q` is within `10 lam` of a vertex `x` of `P`, it has type `A` for all `c` in the window: `A(x) - d((0,b),x) <= Delta`, so `B(y) >= c + d((0,b),x) - C lam^6 >= A(x) + lam^8 - C lam^6 > A(y)`. The vertex `(0,b)*` has type `B`, since `Delta = O(R(n))` in probability and `R(n) = o(W)`. So with probability `>= p_0 - o(1)` there is a switch `z` at distance `>= d_0` from the right face, and by [direction] at both sources at distance `>= 2 D_*^2` from the left face. By A1 and A3 the assumptions of Lemma A4 hold
with probability `>= p_0/2`, integrated over the window. Put `Z(c) = max(0, U + L(c) - U~)` for the `c` in the range named in Lemma A2, and `L(c) = Z(c) = 0` for all other `c`. Filling the free places again does not change the joint law. Hence, for every index separately and then summed,

    ∫ E Z(c) dc >= (p_0 p_1^k g / (8 #I)) min_i H_i - 1/n >= c L^5 / log L .

Choose `C_11` so large that this exceeds `2 lam^(C_10) + 2`. Then `C_n(r) - C_n(r+R_*) = ∫ (E U~ - E U) dc <= ∫ E L(c) dc - ∫ E Z(c) dc + 1/n <= -1`. QED

*Proof of Proposition A.* Summing over steps `R_*`, `C_n(2 delta_0 W) >= delta_0 W/R_*`. By [flat] `C_n(r) <= C q(n)^2` at records. With `W = (n q(n))^(1/2)` this gives `q(n)^(3/2) >= c n^(1/2)/R_*`, and `R_*` is a power of `log n`. So `q(n) >= n^(1/3) (log n)^(-C)` for large `n` in the subsequence, with `C` depending only on the exponent of `R_*`. If the proposition were false for this `C`, there would be a sequence of records violating it, and a subsequence of it as in Lemma A5 gives a contradiction. QED

---

# B. All lengths, and the wandering

In this section `log` means `log n` (or `log r`), and `C_0` is a fixed exponent. By Theorem 2 in the form `q(s) <= s^(1/3) (log s)^C` and by (0.1), outside an event of probability `n^(-10)`:

    (All)   | T(x,y) - |x-y| | <= (|x-y|^(1/3) + 1) log^(C_0)   for all x, y in B(0, n^2).

**Lemma B1 (moving an end).** For every `A_2` there is `A_1` such that on (All), for `|v|` between `n/2` and `2n` and `|v' - v| <= n^(2/3) log^(-A_1)`:

    | T(0,v') - T(0,v) - (|v'| - |v|) | <= n^(1/3) log^(-A_2) .

*Proof.* Let `t = n log^(-A)`, with `A = 3(A_2 + C_0 + 1)`. Let `z` be a vertex of a shortest route from `0` to `v` at distance `t + O(log^2)` from `v`. By (All) `|z| + |z-v| - |v| <= 4 n^(1/3) log^(C_0)`. So the angle `phi` at `v` between the directions to `z` and to `0` satisfies `phi^2 t <= C n^(1/3) log^(C_0)`, that is `phi <= C n^(-1/3) log^((A + C_0)/2)`. Further `T(0,v') - T(0,v) <= T(z,v') - T(z,v) <= |z-v'| - |z-v| + 3 t^(1/3) log^(C_0)`, and the last term is `<= C n^(1/3) log^(C_0 - A/3)`. Finally

    |z-v'| - |z-v| = (|v'| - |v|) + O( |v'-v| phi + |v'-v|^2/t ),

and both errors are `<= n^(1/3) log^(-A_2 - 1)` if `A_1` is large. Exchange `v` and `v'` for the other direction. QED

**Proposition B2.** There is `C` with `sd(T_n) >= n^(1/3) (log n)^(-C)` for all large `n`.

*Proof.* *Records are dense.* Let `s < N` be two consecutive records. Between them `R(t) t^(-rho)` is constant. So `N^(1/3) log^(-C) <= R(N) <= C R(s) (N/s)^rho <= s^(1/3) log^(C) (N/s)^rho`, and `N/s <= log^(C')`. At a record `N`, [negative] and `E T_N >= N` give `sd(T_N) >= c q(N) >= N^(1/3) log^(-C_7)`.

Given `n`, choose a record `N` between `n log^A` and `n log^(A + C')`. Let `j = floor(N/n)`. Suppose `sd(T_n) <= n^(1/3) log^(-A_5)`. On (All) a shortest route from `0` to `N e_1` stays within `N^(2/3) log^C` of the axis, by (All) at a point of the route. Cut it at the lines `x_1 = in`, `i = 1, ..., j`. On these lines take grid points with spacing `n^(2/3) log^(-A_1)`; there are at most `log^C` of them in the range. For grid points `u, v` on neighbouring lines `|u-v| = n + O(N^(4/3) log^C/n) = n + O(n^(1/3) log^C)`. This is less than `n^(2/3) log^(-A_1)`,
so by Lemma B1 `T(u,v) - |u-v|` has the law of `T_n - n` up to an error `n^(1/3) log^(-A_2)`. By Chebyshev's inequality `|T(u,v) - |u-v| - E(T_n - n)| <= 3 n^(1/3) log^(-A_2)` for all these pairs at the same time, outside an event of probability `<= log^(C + 2A_2 - 2A_5)`. Lemma B1 compares `T(u,v) - |u-v|` for neighbouring pairs, so on this event, for *all* vertices `u, v` in the range and within `log^2 n` of neighbouring lines,

    T(u,v) = |u-v| + E(T_n - n) + O( n^(1/3) log^(-A_2) ) .

(The grid serves only for the union bound; the crossing points are not moved.) Sum this over the crossing points of the route: the sum of the `|u-v|` is at least `N - O(log^2 n)`. Sum it over the points `(in, 0)`: this gives an upper bound for `T_N`, with the sum `N`. So `T_N = N + j E(T_n - n)` up to

    C j n^(1/3) log^(-A_2) + n^(1/3) log^(C_0)  <=  N^(1/3) ( log^(A + C' - A_2 + 1) + log^(C_0 - A/3) ) ;

the second term is for the last step, which can be much shorter than `n`; for it use (All) at the crossing point itself. Choose `A` large, then `A_2`, then `A_1` by Lemma B1, then `A_5`. So `T_N` is within `N^(1/3) log^(-C_7 - 1)` of a constant outside an event of probability `<= log^(-A_6)`, `A_6` as large as we like, and there `E(T_N - N)^4 <= N^(4/3) log^C`. Hence `sd(T_N) <= 2 N^(1/3) log^(-C_7 - 1)`; contradiction. QED

**Proposition B3.** There are `A_3` and `C` such that the wandering satisfies `P(T_r <= r^(2/3) (log r)^(-A_3)) <= C/r` for all large `r`.

*Proof.* `T_r` is the wandering; lengths are called `X`. Let `sd(X) >= s^(1/3) log^(-C_8)` for the length `X` at every large distance `s` (Proposition B2).

*Step 1: one length `s`.* Let `Y = s^(2/3) log^(-A)`. For a horizontal segment of length `s` let `U` be the event that there are vertices `u, v` within `log^2 r` of the vertical lines through its left and its right end, at height at most `Y` above or below the segment, and a shortest route from `u` to `v` which stays within `Y` of the line of the segment. **Claim:** `P(U) <= 1 - p` with `p = log^(-C_9)`, if `A` and `C_9` are large.

Suppose `P(U) > 1 - p`. Take the two parallel segments at heights `0` and `4Y`, with events `U_1, U_2` and lengths `X^(1), X^(2)`. Let `X_1` be the smallest cost of a path between vertices `u, v` as above that uses only edges within `1.2 Y` of the first line which are decided by the points within `1.4 Y` of it; `X_2` in the same way for the second line. `X_1` and `X_2` are independent and have the same law. Let `A_2 = C_8 + 1` and `A >= A_1 + 1`. By Lemma B1, used at both ends, on (All) the costs `T(u,v)` for all these `u, v`, on both lines, differ from each other by at most
`Delta := 4 s^(1/3) log^(-A_2)`. Always `X_1 >= min T(u,v) >= X^(1) - Delta`, and on `U_1` also `X_1 <= X^(1) + Delta`. The same holds for `X_2`. By the union bound `U_1` and `U_2` both hold with probability `>= 1 - 2p`. (They are not independent, and this is not used.) So `|X_1 - X_2| <= 3 Delta` with probability `>= 1 - 3p`. As `X_1, X_2` are independent, there is a number `a` with `P(|X_1 - a| <= 3 Delta) >= 1 - 3p`, hence `P(|X^(1) - a| <= 4 Delta) >= 1 - 5p`. Therefore

    Var X^(1) <= E (X^(1) - a)^2 <= 16 Delta^2 + ( E (X^(1) - a)^4 )^(1/2) (5p)^(1/2) <= 16 Delta^2 + s^(2/3) log^C p^(1/2) ,

because `|a - s| <= s^(1/3) log^C`. For `C_9` large this is smaller than `s^(2/3) log^(-2 C_8)`; contradiction.

*Step 2: many pieces.* Let `j = ceil(log^(C_9 + 2) r)`, `s = r/j` and `Y = s^(2/3) log^(-A)`. Suppose a shortest route from `0` to `r e_1` stays within `Y` of the axis. Cut it at its first visits to the lines `x_1 = is`, `0 <= i <= j`. Each piece between two neighbouring cuts is a shortest route between its ends and stays within `Y` of the axis. (The cut points are vertices within `log^2 r` of the lines, as in the definition of `U`.) So the event `U` holds for each of the `j` segments. By the local version at scale `s`, outside an event of probability `<= r^(-10)`, `U` for the segment `i` is decided by the points within distance `C s` of it.
So these events are independent within each of a fixed number `b` of residue classes, and

    P(the route stays within Y) <= (1 - p)^(j/b) + r^(-10) <= exp(-(log^2 r)/b) + r^(-10) <= C/r .

Finally `Y >= r^(2/3) log^(-A_3)`. QED

Theorem 3 follows from Propositions B2, B3 and Theorem 2.
