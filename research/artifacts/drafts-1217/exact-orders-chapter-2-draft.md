# Exact orders, chapter 2. Costs in the free plane and in the cut map
**Status, 17 December 2026: a written proof, not yet accepted.** Chapter 2 of 4 for the open question `shortest-routes-in-proximity-networks-have-kpz-exponents`. One reader, an AI agent who did not write it, has read every line of the four chapters, found one condition misstated and several small inaccuracies, and no other error. They are changed here; the changed lines are not confirmed yet. A second, independent reading is under way. Until both have accepted it, this text proves nothing for this graph.

Notation and results of chapter 1. The arguments of Sections 2 to 6 are those of Sections 3 and 4 of `growth.tex` (github.com/scottnarmstrong/FPP-fluctuations), written out for networks; earlier sources for the single
steps are named there (Armstrong and Bou-Rabee arXiv:2610.42124, Basu, Sidoravicius and Sly arXiv:2312.14143, Howard and Newman, Newman and Piza). New here: networks instead of densities, and the faces of the cut map.

`T_s = T(0, s e_1)`. For a random variable `X`, `|X|_1 = inf{ a > 0 : E exp(|X|/a) <= 2 }`. The maximum of `N` variables of norm `<= a` has norm `<= C a log(2N)`. `E T_s >= s`, because `E T_s` is subadditive and `E T_s / s -> 1`. The law of `T(x,y)` depends on `|x-y|` only.

## 1. Local errors and local events

**(1.1)** *For cells `q, q'` and `t >= 1`, with probability `>= 1 - C e^(-ct)` we have `T(u,u') <= K(|x_q-x_(q')| + t)` for all vertices `u in q`, `u' in q'` and also for `u = x_q*`, `u' = x_(q')*`.*
In the proof of Theorem 1 in Part 1 take for `S` the squares that meet `q`, `q'` or the segment between their centres. The points `y*, z*` are used there only through the fact that they lie in the region `W`, and `W` contains `S`.

For a cell `q` let `e(q)` be the largest cost of a way from a point of a road in `q` to `x_q*`. By Lemma 2.1 of chapter 1 and (1.1), `P(e(q) > t) <= C e^(-ct)`. If a route of `G` leads from a point in `q` to a point in `q'`, then

    cost >= T(x_q, x_(q')) - e(q) - e(q').                                                                      (1.2)

The maximum of `e(q)` over `N` cells has norm `<= C log(2N)`. We call such terms *local errors*.

*The event `N_a(x)`,* with a constant `B`, for `a >= 1`: every disc of radius `a/100` with centre in `B(x, (C_1 - 1/100) a)` holds a vertex, and any two vertices `u, v in B(x, B a)` are joined by a route in `B(x, C_1 a/2)` of cost `<= K(|u-v| + a)`. Here `C_1` is large, depending on `B`. By (1.1) of chapter 1 all roads in `B(x, C_1 a/2)` are determined by `w` in `B(x,C_1 a)`, so `N_a(x)` is decided there.
On it, a shortest route between two such vertices stays in `B(x, C_1 a/2)`, since leaving costs more; so these costs are determined in `B(x,C_1 a)`. By (1.1), `P(N_a(x)^c) <= C a^C e^(-ca)`. The rate is linear in `a`; this will be needed.

## 2. The size of the deviation

`q(s) = |T_s - s|_1` for integers `s >= 1`. It is finite by (1.1). By the subadditive ergodic theorem `T_s/s -> 1` in probability, and `E exp(lambda T_s/s)` is bounded for every `lambda`, for `s >= s(lambda)`. So `q(s) = o(s)`. For real `s >= 1`, `|T_s - s|_1 <= q([s]) + C`.

Let `alpha = 1/100` and

    R(t) = t^alpha max(1, max over integers u <= t of q(u) u^(-alpha)),    w(t) = (t R(t))^(1/2).

`R(t) = o(t)`, `R(t) >= t^alpha`, and `R(t) t^(-alpha)` is nondecreasing. An integer `L` with `q(L) = R(L)` is a *record*.

**Setting for Lemmas 2.1 and 2.2.** `0 < alpha <= 1/3`; `L -> infinity`; `A_L >= L^alpha`, `A_L/L -> 0`; `Q_s = (s/L)^alpha A_L`, `W_s = (s Q_s)^(1/2)`; and `q(s) <= Q_s` for the integers `s <= L`. So `Q_s >= s^alpha`. The choice `A_L = R(L)` is always possible. We fix an upper bound for `s/L`; `s ~ L` means that `s/L` is also bounded below. Constants may depend on the upper bound and on `alpha`; how
large `L` has to be may depend on both bounds.

**Lemma 2.1 (cells).** Let `s ~ L`, and let `I, J` be intervals of length `<= W_s` on two parallel lines at distance `s`, whose centres differ along the lines by at most `B s`. Let `Z(I,J) = sup |T(v,w) - |v-w||` over `v in I`, `w in J`. For every `lambda`, `E exp(lambda Z(I,J)/Q_s) <= C(B,lambda)`. For some `lambda > 0` this holds also for two rectangles with the same
centres, of diameter `<= s/128`, within distance `C_0 W_s` of the line through the centres.

*Proof.* **Short connections.** Let `e` be a unit vector, `16 <= t <= L`, and let `P` be a rectangle with centre `te`, a side parallel to `e`, diameter `<= t/8`, within distance `D W_t` of the axis `Re`. We claim

    sup over z in P of ( T(0,z) - e.z )  <=  C D^2 Q_t + U,      |U|_1 <= C Q_t,   C independent of D.         (2.1)

Halve both sides again and again. For a rectangle of generation `j` with centre `z_j` put `y_j = z_j - 2^(-j) t e`; so `y_0 = 0`. If `z_(j+1)` is a child, `y_(j+1) - y_j` is `2^(-j-1)` times a corner of `P`. Its length is between `2^(-j) t/3` and `2^(-j) t`, and it exceeds its projection to `e` by at most `C D^2 2^(-j) Q_t`. There are at most `C 4^j` such steps; the maximum of the
errors has norm at most `C (j+1) Q_(2^(-j) t) = C (j+1) 2^(-j alpha) Q_t`. Stop when `2^(-j) t < t^(alpha/2)`, and reach all points of the small rectangle by (1.1), with an error of norm `<= C t^(alpha/2) log t <= C Q_t`. The series converge. This is (2.1).

**First bound.** Prolong the segment of the centres by `s/16` on both sides to `v_0, w_0`. Then `T(v,w) >= T(v_0,w_0) - T(v_0,v) - T(w,w_0)`; with (2.1) for the last two, and since the projections add up, `T(v,w) >= |v-w| - C Q_s - U'`. For an upper bound shorten the segment by `s/16` and add two connections. So `|Z(I,J)|_1 <= C Q_s` if `s <= c(B) L`, and the same for the rectangles.

**Larger exponents.** Let `a ~ L`, `a <= c L`, and `l = ka` with an integer `k >= 1`. We show for small fixed `theta`

    E exp( theta (l - T_l)/Q_a ) <= C^k   for all k,                                                          (2.2)
    E exp( theta (T_l - l)/Q_a ) <= C^k   if also k <= a^(alpha/2).                                           (2.3)

*(2.2).* Draw cuts perpendicular to the segment at distances `a`, and divide each into cells of length `W_a` centred at the multiples of `W_a`. Cut a shortest route from `0*` to `(l e)*` at its first hits of the successive cuts. The piece number `i` leads from a cell `j` to a cell `j'`; put `d = j' - j`. Let `Y_i(j,j')` be the infimum of the costs of such pieces (for the first and the last step the given
vertices take the place of a cell). If `|d| W_a > B_0 a`, with `B_0` large, a piece costs at least `m(|d|-1) W_a >= a + c|d| W_a`. If `|d| W_a <= B_0 a`, the first bound, (1.2) and the length of the chord give

    Y_i(j,j') >= a + c d^2 Q_a - C Q_a - Z_i,      |Z_i|_1 <= C Q_a.

If `N_a` holds around the initial cell (with `B = 3 B_0 + 3`), `Y_i(j,j')` is determined in a disc of radius `C_1 a` around it. If `N_a` fails, replace `Y_i(j,j')` by the lower bound `m a`; the disc is large enough to decide this. After this change `Y_i` is local, and since `Q_a >= a^alpha`,

    E exp( b theta (a - Y_i)/Q_a ) <= C e^(-c d^2) + e^(b theta a^(1-alpha)) C a^C e^(-ca) <= C e^(-c|d|),

because `|d| <= B_0 a/W_a <= C a^(1/2)`. For a fixed list of cells the variables with `i` in one residue class modulo a constant `b` are independent. By Hölder the exponential moment for this list is at most `prod C e^(-c|d_i|)`. Sum over all lists.

*(2.3).* If `N_a` holds around all `k+1` points of division, `T_l - l` is at most the sum of local variables `(T_i - a) 1_(N_a)`, and Hölder gives `C^k`. The probability that one of these events fails is `<= k C a^C e^(-ca)`. By (1.1), `E exp(2 theta T_l/Q_a) <= C exp(C k a^(1-alpha))` for small `theta`. By Cauchy-Schwarz the failure contributes at most `C a^C exp(C a^(1-alpha/2) - ca/2) <= 1`.

Now let `l ~ L`. Since `Q_(l/k) = k^(-alpha) Q_l`, a large fixed `k` gives `E exp(lambda |T_l - l|/Q_l) <= C(lambda)`.

**Back to sets.** For intervals repeat the first bound with prolongations of length `tau s`, `tau` small and fixed; `W_s = o(tau s)`. By (2.1) with `D = tau^(-(1+alpha)/2)` the connections have a deterministic cost `C tau^(-1) Q_s` above the projection and a random error of norm `<= C tau^alpha Q_s`. With Hölder and `tau` small every `lambda` is possible. For rectangles keep `s/16`; if this is larger than `L`, treat
the boundedly many generations above `L` with the bound just proved. QED

**Lemma 2.2 (tube).** For intervals as in Lemma 2.1 with `B = 1` and `1 <= H <= s/W_s`: outside an event of probability `<= C exp(-c H^2)`, every route of `G` from a road point (or nearest vertex) in `I` to one in `J`, whose cost is within 1 of the smallest, stays within `H W_s` of the line through the centres.

*Proof.* Outside probability `C e^(-cs) <= C e^(-cH^2)` all these routes lie in a disc of radius `C s`. Take `v_0, w_0` on the line so far outside that the disc lies between them, at distances comparable to `s`. Prolong the routes to `v_0, w_0`. By Lemma 2.1 the total cost is at most `|v_0 - w_0| + C Q_s + U`, `|U|_1 <= C Q_s`. Cover the disc by rows of rectangles at heights `j W_s`, of width `W_s` across and length `c s/(1+|j|)` along the line;
row `j` has at most `C(1+|j|)` of them. Each lies within `C W_s` of the two lines from its centre to `v_0` and `w_0`. By Lemma 2.1 and (1.2), a route through a road point of such a rectangle costs at least `|v_0-w_0| + c j^2 Q_s - C Q_s - U_j` with `|U_j|_1 <= C Q_s`, since `(jW_s)^2/s = j^2 Q_s`. So a visit forces `U + U_j >= (c j^2 - C) Q_s`. Sum over the rectangles with `|j| >= H-1`. QED

## 3. Limits at records

Let `L` run through a sequence of records tending to infinity, `Q = R(L)`, `W = (LQ)^(1/2)`. For rational `u < v` let

    D^L_(u,v)(x,y) = ( T((uL,xW),(vL,yW)) - (v-u)L )/Q,       K_r(x,y) = (y-x)^2/(2r).

**Lemma 3.1.** On a subsequence these fields converge jointly in law, locally uniformly in `x, y`, to continuous fields `D_(u,v)`.
1. The law is stationary in time; intervals without common interior points give independent fields; `D_(u,v)(x,y) = min_z ( D_(u,r)(x,z) + D_(r,v)(z,y) )` for `u < r < v`.
2. `S_(u,v) = D_(u,v) - K_(v-u)` at a fixed `(x,y)` has the law of `D_(0,v-u)(0,0)`. For fixed `v-u` the supremum of `|S_(u,v)|` over a product of two unit intervals has exponential moments of all orders, bounded uniformly in the intervals. `E exp|D_(0,1)(0,0)| = 2`.
3. Let `r > 0` be rational, `h, lambda > 0`, `I_j = [hj - h/2, hj + h/2]`, `Y_j = min of D_(0,r) over I_0 x I_j`. With a constant `b`, `sum_j ( E exp(-lambda Y_j) )^(1/b) >= 1`.

*Proof.* `T` is constant in cells of nearest points; on unit scale it varies by local errors, `O(log L) = o(Q)`. So we may interpolate it from a unit grid.

*Compactness.* For duration `t` and shift `b` the chord gives `phi(t,b) = b^2/((t^2 + (Q/L) b^2)^(1/2) + t) -> b^2/(2t)`. By Lemma 2.1 the difference from this has exponential moments, bounded on compact sets, and for unit intervals uniformly in their position. Now compare two end points, whose times differ by `dt` and places by `db`. Cut at the common time `tau` before the first of them, `|dt| <= tau/2`. By Lemma 2.2 with probability close to 1 all routes needed cross this
cut in `[-HW,HW]`. Replace the last piece of one route by a connection from its crossing to the other end. By Lemma 2.1 at length `tau L`, where `Q_(tau L) = tau^alpha Q`, with at most `C_H tau^(-C)` pairs of cells, the random error is at most `C_H tau^alpha log(2/tau) Q` in norm; the change of `phi` is `<= C_H(|db|/tau + |dt|/tau^2)`. Choose `H`, then `tau`, then the changes. The same at the other end. This gives compactness in the uniform topology, and it shows that small changes of the times do not matter.

*Item 2.* Turn the segment to the axis; its length differs from the duration by `O(Q)`, which is accounted for by `K`. At a record, `E exp(|T_L - L|/Q) = 2`, since this moment is finite and continuous near the parameter `1/Q` by Lemma 2.1. Pass to the limit with a larger parameter.

*Item 1.* Before the limit, composition holds up to local errors: cut a shortest route at its first hit of the cut. By Lemma 2.2 the minimum may be restricted to a compact set. In the limit the suprema of `|S|` over pairs of integer unit intervals grow at most like the logarithm of the indices; so the quadratic term keeps the minimum in a compact set for all `x, y`. *Independence.* For groups of intervals at positive distance divide into steps of a small length `tau`. By `N_(tau L)`, with probability tending to 1 the
step costs for finitely many places depend on `w` within `C tau L` of the cut. So they are asymptotically independent, and by composition so are the fields of the intervals. If intervals touch, shorten one of them and use continuity in time.

*Item 3.* Use steps of length `rL` and cells of length `hW` in the proof of (2.2), with `Y_j^L` in place of `Y_i`, reduced by `rL` and divided by `Q`. For all `k`

    E exp( (lambda/(bQ)) (krL - T_(krL)) ) <= ( sum_j ( E exp(-lambda Y_j^L) )^(1/b) )^k .

By Jensen the `k`-th root of the left side is at least `exp( (lambda r L/(bQ)) (1 - E T_(krL)/(krL)) )`, which tends to 1 for `k -> infinity`. So the sum is `>= 1` for every `L`. Its terms converge by Lemma 2.1 and are at most `C e^(-c|j|)`. QED

**Lemma 3.2.** There are `p_*, c_* > 0` such that `P(T_L <= L - c_* R(L)) >= p_*` for every large record `L`. Every limit has `Var D_(0,1)(0,0) >= c > 0`, uniformly.

*Proof.* Otherwise there are records on which the negative part of `(T_L-L)/Q` tends to 0 in probability. In the limit `S_(0,1) >= 0` everywhere. By item 2, `S_(0,1)(0,0) > 0` with positive probability. So for some `d, p_0 > 0`, `S_(0,1) > 0` on `[-2d,2d]^2` with probability `>= p_0`. Use item 3 with `h = d` and an integer `r = k`. As the corrections are `>= 0`, `Y_j >= d^2 (|j|-1)_+^2/(2k)`. If `Y_j = 0`, there is a
minimizing chain of `k` steps with no shift and no correction, starting in `I_0`; this is impossible if one of the `k` independent unit fields is positive on `[-2d,2d]^2`. Let `lambda -> infinity`: only `j = -1, 0, 1` remain, and `1 <= 3(1-p_0)^(k/b)`. This is false for large `k`. As `E T_L >= L`, the first claim and uniform integrability give the second. QED

**Proposition 3.3.** With `beta = 7/10`: `(t/s)^alpha <= R(t)/R(s) <= C (t/s)^beta` for `1 <= s <= t`.

*Proof.* The left side is clear. *A fixed ratio.* Let `L` run through records, `s <= L`, `s/L -> a in (0,1]`, `R(s)/R(L) -> b in [0,1]`, and let the fields converge. We show

    1 <= C b a^(-1/2) log(2/a).                                                                                  (3.1)

Divide `[0,1]` into `N = ceil(4/a)` steps. `L/N` lies between `s/6` and `s/2`, so the correction of a step at a fixed place has norm `<= b`. If `b = 0`, all steps are deterministic, and so is `D_(0,1)(0,0)`, against Lemma 3.2. Let `b > 0`. Take cells of length `(b/N)^(1/2)`, and let `U_i(j,k)` be the supremum of the correction of step `i` on the cells `j, k`, divided by `b`. By Lemma 2.1 with reference length `s` its norm is `<= C`.

`D_(0,1)(0,0)` is the minimum over chains `0 = z_0, z_1, ..., z_N = 0` of the sum of `N(z_i - z_(i-1))^2/2` and the corrections. The minimum is attained, since the quadratic part is at least half the square of the largest height and the corrections grow only logarithmically. Choose a minimizing chain by a fixed rule; let `j_i` be its cells and `P = sum (j_i - j_(i-1))^2`. The quadratic part is at least `b(cP - CN)`. So

    c P <= C N + D_(0,1)(0,0)/b + sum_i U_i(j_(i-1),j_i).

The chain 0 shows that the expectation of the middle term is `<= CN`. The supremum over all lists of `sum U_i - cP/2` has expectation `<= CN`: take a small exponential moment and sum over lists; the steps are independent. So `E P <= CN`. Now replace the field of step `i` by an independent copy, with suprema `U'_i`. The old chain shows that the minimum grows at most by `b (U_i + U'_i)(j_(i-1),j_i)`. The supremum over `i,j,k` of `(U_i+U'_i)(j,k)/log(2+N+|j|+|k|)` has a bounded fourth moment, the cells
in question are at most `(NP)^(1/2)`, and `log(2+N+P)` has fourth moment `<= C log^4(2+N)`. By the Efron-Stein inequality `Var D_(0,1)(0,0) <= C N log^2(2+N) b^2`. With Lemma 3.2 this is (3.1).

*Iteration.* Let `B` be a large constant and suppose `R(Bt) > B^beta R(t)` for a sequence `t -> infinity`. The maximum in the definition of `R(Bt)` is then attained at some `L in (t,Bt]`, and `L` is a record. Take limits with `t/L -> a in [1/B,1]`. As `R(Bt) = (Bt/L)^alpha R(L)`, (3.1) gives `B^beta <= C (Ba)^alpha a^(-1/2) log(2/a) <= C B^(1/2) log(2B)`, which is false for large `B`. Iterate. QED

## 4. Many steps, and the shape

**Lemma 4.1.** Let `l/k >= C(B,nu)` and `k <= (l/k)^(alpha^2/4)`. For `0 <= d <= B l` and `u >= nu`

    P( |T_d - d| > u k R(l/k) ) <= C(B,nu) exp(-c(B,nu) u k).

*Proof.* Let `a = d/j`. Use (2.2) and (2.3) with `L = a/c`, `A_L = R(L)`, where `Q_a >= c R(a)` and `Q_a <= R(a/c) <= C R(a)` by Proposition 3.3: `E exp(theta |T_d - d|/R(d/j)) <= C^j` if `d/j` is large and `j <= (d/j)^(alpha/2)`. If `d <= c nu k R(l/k)`, use (1.1): the probability is at most `C exp(-c u k R(l/k))`. Otherwise let `j = max(1, [gamma k])`, `gamma` small. Then `d/j >= c R(l/k) >= c(l/k)^alpha`, so the conditions hold, and `R(d/j) <= C_B gamma^(-beta) R(l/k)`. By Markov the
probability is `<= exp(C gamma k + C - c gamma^beta u k)`. As `beta < 1`, a small `gamma` does it. QED

**Lemma 4.2 (shape).** Fix `C_1`. There is `sigma > 0` such that for large `r`, outside an event of probability `<= C exp(-c r^sigma)`, for a fixed disc `B` of radius `C_1 r`:
1. every route of `G` between two road points `x, y in B` costs at least `|x-y| - r^(0.9)`, and `T(x,y) <= |x-y| + r^(0.9)`;
2. if `n >= r/C_1`, then `d(x,y) <= |x-y| + C r^(0.96)` for all `x, y in M_n ∩ B`.

*Proof.* (1) `q(s) <= C s^(0.7)`; union over pairs of cells, with (1.2). (2) Move `x, y` by at most `C r^(0.95)` to points at distance `>= r^(0.95)` from the faces; by Lemma 6.2 of chapter 1 this costs `C r^(0.95)`. Divide the new segment into at most `C r^(0.05)` steps of length `<= c r^(0.95)`. Shortest free routes for them stay in `S`. By (1) each costs at most its length plus `r^(0.9)`. QED

## 5. Directions

A route in `M_n` that starts on the left face has a last point `z_0` on this face. **From `z_0` on, until it reaches the right face, it is a route of `G`**, so Lemma 4.2(1) applies. Before `z_0` we use only `d >= m|x-y|`. In this way it does not matter whether the paved face is a fast lane.

**Lemma 5.1.** For large `R_0`, uniformly in `n` and `a`: outside an event of probability `<= C exp(-c R_0^sigma)`, for every route from `o_a` to the right face of cost `<= F(a) + R_0^(1/2)`
1. the last point `z_0` on the left face satisfies `|z_0 - o_a| <= R_0^(0.6)`;
2. every point `x` of the route with `|x - o_a| >= R_0` satisfies `(x-o_a).e_1 >= |x-o_a|/2`.

*The same is true for free routes from `0` to `n e_1` within 1 of the smallest cost, at both ends, with `z_0 = 0`.*

*Proof.* Write `o = o_a`. We may assume that some point of the route has distance `>= R_0^(0.6)` from `o`. For `r = 2^i R_0^(0.6)`, `i >= 0`, assume Lemma 4.2 for discs of all radii between `r^(0.01)` and `C r` with centres in a unit net of `B(o, Cr)`, as long as `r <= C n`. The failure has probability `<= C exp(-c R_0^sigma)`, with a smaller `sigma`. As `F(a) <= C(n + R_0^(0.1))` outside such an event (Lemma 6.2 of chapter 1), the route has length `<= C(n + R_0^(1/2))`, so `n >= c R_0^(0.6)`. The piece between two points of the
route is within `R_0^(1/2)` of the smallest cost.

*Stable directions.* Let `Y = max(|z_0-o|, R_0^(0.6))`. Let `x, y` be points after `z_0`, in this order, with distances from `z_0` between `d_0` and `4d_0`, `d_0 >= Y^(0.9)`. Then `|x-z_0| + |y-x| <= |y-z_0| + C d_0^(0.96)`, since `R_0^(1/2) <= d_0^(0.96)`. By the cosine law the directions from `z_0` to `x` and `y` differ by at most `C d_0^(-0.02)`. Double the distance again and again until the end `f` on the right face. So the direction to `x` differs from the direction to `f` by at most
`C Y^(-0.018)`.

*The direction of the end.* `m|z_0-o| + |f-z_0| - C|f-z_0|^(0.96) <= F(a) + R_0^(1/2) <= n + C n^(0.96)`, and `|f-z_0| >= n`. So `f - z_0` has an angle `<= C n^(-0.02)` with `e_1`, and `|z_0-o| <= C n^(0.96)`.

*Item 1.* Suppose `y_0 = |z_0-o| > R_0^(0.6)`. Take the point `x` after `z_0` with `|x-z_0| = d_0 = (4/m) y_0`; it exists, since `d_0 < n`. Then `x = z_0 + d_0 e_1 + O(d_0 y_0^(-0.018))`, so `|x-o| <= d_0 + y_0^2/(2d_0) + O(d_0 y_0^(-0.018)) <= d_0 + (m/8) y_0 + o(y_0)`. But the cost from `o` to `x` along the route is at least `m y_0 + d_0 - C d_0^(0.9)` and at most `|x-o| + C d_0^(0.96) + R_0^(1/2)`. This is
impossible for large `y_0`.

*Item 2.* The part up to `z_0` costs at most `K R_0^(0.6) + R_0^(1/2)`, so it stays in `B(o, R_0/4)`. A later point `x` with `|x-o| >= R_0` has distance `>= R_0/2` from `z_0`, and its direction from `z_0` is nearly `e_1`. For free routes `z_0 = 0`, the direction of the end is given, and at the other end one reads the route backwards. QED

**Corollary 5.2.** `E F(0) >= n - C (log n)^C`.

*Proof.* Let `g = (log n)^2`. Put strips `S_i = [i(n+g), i(n+g) + n] x R`, `i = 0,...,k-1`, one after the other. Let `F_i(j)` be the cost across strip `i` from height `j`, computed with the points of `w` within `g/3` of the strip only. Different strips are independent. With probability `>= 1 - e^(-c g)` this change does not affect costs from a given height, since the routes stay in a square of side `Cn` and `rho(q) <= g/3` for all its cells. Start in strip 0 at height 0; from the end point in strip `i` go to the nearest integer
height at the beginning of strip `i+1`. This height is independent of strip `i+1`. By Lemma 5.1 the part of each route on and near the left face, up to `z_0`, can be replaced by a free route at a mean cost `<= C`; the passages between the strips have mean cost `<= C g`. This gives a free route from `0` to the line `x_1 = k(n+g) - g`, and with Lemma 4.2

    k(n+g) (1 - o(1)) <= E(cost) <= k ( E F(0) + C g + 1 )      (k -> infinity).      QED

## 6. Crossings of a rectangle, and flat ends

For a rectangle `X` call a route of `G` *certified in `X`* if `B(x_q,rho(q)) ⊂ X` for every cell `q` which it meets. By Lemma 2.1 of chapter 1, whether there is such a route with given properties depends on `w` in `X` only.

**Lemma 6.1 (fast crossing).** There are `B_1, c_1, p_1 > 0` such that for every large record `s`, with probability `>= p_1`, there is a route certified in `[0,s] x [-B_1 w(s), B_1 w(s)]`, from a point within `s^(alpha/2)` of `0` to a point within `s^(alpha/2)` of `s e_1`, of cost `<= s - c_1 R(s)`.

*Proof.* By Lemma 3.2 and Lemma 2.2, with `B_1` large, with probability `>= p_*/2` the shortest route from `0*` to `(s e_1)*` costs at most `s - c_* R(s)` and stays within `B_1 w(s)/2` of the axis. Apply Lemma 5.1 with `R_0 = s^(alpha/2)/2`: outside a small event the part between the last visit to `B(0,R_0)` and the next visit to `B(s e_1,R_0)` stays at distance `>= R_0/3` from the lines `x_1 = 0` and `x_1 = s`. All `rho(q)` that matter are `<= R_0/10`, outside a small event. Take this part. QED

**Lemma 6.2 (flat).** Along records `n -> infinity`, with `Q = R(n)`, `W = w(n)`: `E|F(0)-n|^4 <= C Q^4`; `P(F(0) <= n - c_1 Q/2) >= p_1/2`; and for large fixed `H`, outside an event of probability `<= C exp(-c H^2) + o(1)`, every route for `F(0)` of cost within 1 of the smallest stays in `|x_2| <= H W`.

*Proof.* *Upper side.* Take the shortest free route from `0*` to `(n e_1)*`. By Lemma 5.1 outside an event of probability `C exp(-c n^sigma)` it lies in `S`, except within `n^(alpha/2)` of its ends. So `F(0) <= T_n + C n^(alpha/2)`. Since `|T_n - n|_1 = Q`, `P(F(0) > n + uQ) <= C e^(-cu) + C e^(-c n^sigma)`; on the exceptional event use that all moments of `F(0)/n` are bounded. This gives the upper fourth moment, and with Lemma 6.1 the second claim.

*Lower side.* Let `z_0` be the last point on the left face and `f` the end, in the cells `j` and `j'` of length `W`. If `|j|, |j'| <= C n/W`, the cost is at least

    m(|j|-1)W + n + c(j'-j)^2 Q - C Q - Z,      |Z|_1 <= C Q,

by Lemma 2.1. (Beyond this range use (1.1) and `F(0) <= Cn`.) As `W >= Q`, the sum over `j, j'` gives `P(F(0) < n - uQ) <= C e^(-cu)`. If one of `|j|, |j'|` is `>= H`, compare with the upper side at `u = cH^2`: the error must be of order `(H + (j'-j)^2)Q`. For `j`, Lemma 5.1 with `R_0 = n^(alpha/2)` even gives `z_0` near `0`, outside a small event; so `j = 0`, and the sum over `|j'| >= H` is `<= C e^(-cH^2)`.

*The whole route.* Up to `z_0` it stays within `n^(alpha/2)` of `0`. From `z_0` on it is a free route between cells with `|j'| <= H`. As in the proof of Lemma 2.2, prolong it to distant points on the axis, at an extra cost `<= C H^2 Q`, and sum over the rectangles in the rows `|j| >= C H`. Rename `H`. QED

## 7. A lower bound by a power, and many records

**Proposition 7.1.** `q(n) >= c n^(1/20)` for large `n`.

*Proof.* This is the paragraph "A power lower bound without condition (S)" in Section 2 of Part 2 (`planar-road-nets-fluctuate-at-most-by-cube-root-proof`), read there by two readers. It speaks about free costs only and uses, in the notation of this chapter, Lemma 2.2, Proposition 3.3 and Lemma 4.2. The idea of fast discs in a tube is that of Newman and Piza, in the form given to it in `growth.tex`; `mu > 1` and the fast disc for networks are proved in Part 2. QED

**Corollary 7.2.** For large `h` at least `c log h` of the intervals `(2^j, 2^(j+1)]` inside `[h^100, h^4000]` contain a record. For all these records `R(s) >= h^4`.

*Proof.* `b_j = log_2( R(2^j) 2^(-alpha j) )` is nondecreasing with bounded increments, and it grows only if `(2^j,2^(j+1)]` contains a record. By Propositions 7.1 and 3.3, `(1/20 - alpha) j - C <= b_j <= (beta - alpha) j + C`. As `4000 (1/20 - 1/100) = 160 > 69 = 100 (7/10 - 1/100)`, `b_j` grows by at least `c log h` over the range. `R(s) >= c s^(1/20) >= c h^5`. QED
