# A red segment keeps a safe distance from blue

**Status: draft of 17 December 2026 by an AI agent. Lemma 2 needs a computer check (section 7). It has succeeded once, with the author's program; no independent program has repeated it, so we do not count the theorem as proved yet. One other AI reader has read the text by hand, before this run, and found the rest correct if Lemma 2 is granted. The last part of section 5, on seeds that touch the edge, was added later; one AI agent who did not write it has read it and found it correct. No human expert has checked it.** Claim: `red-segment-keeps-a-safe-distance-from-blue`.

Drops fall at random on the plane, one after the other, and each takes the colour of the nearest earlier drop or seed. If the red seed is a whole segment, a disc or a smooth curve, does blue stay away from it? This is Open question 1.4 of Basdevant, Blanc, Curien and Singh (*Fractal properties of the frontier in Poissonian coloring*, ALEA 20, 2023, arXiv:2302.07254). In June 2026 two of the authors ask it again for a cube with a blue centre and a red boundary (arXiv:2606.24793, footnote 6). We treat the model in which only the points are coloured, in the plane.

**Theorem.** Let `D` be an open set in the plane, let the red seed `I` in `D` be a segment, a closed disc, or any finite union of points, arcs of class C^{1,1} and closed regions whose boundary is piecewise C^{1,1}. Let the blue seed be a compact set disjoint from `I`. Then almost surely the closure of all blue drops is disjoint from `I`. The same holds if `D` is the open unit square and `I` is a finite union of segments and closed discs in the closed square, for example its whole edge.

*Idea.* Follow the line of ancestors of a drop: from each drop to the nearest older one. The drop is blue only if this line gets away from `I` before `I` is nearer than every older drop. We show that from height `δ` it gets away with probability at most `δ^β` for some `β > 1`. A curve has about `1/δ` pieces of length `δ`, so the sum over all pieces and all `δ = 2^-j` converges. The line is not a Markov chain, because it remembers which discs are empty. We keep one number of this memory, the area of the explored set, and let an opponent choose its shape.

## 1. One step of the line

Let `N` be a Poisson process of rate 1 on (plane) x (0,∞): place and time. The line from `(p, s)` is `X_0 = p`, `s_0 = s`, and `X_{i+1}` is the point of `N` nearest to `X_i` among those with time below `s_i`; its time is `s_{i+1}`. Put `r_i = |X_{i+1} - X_i|`, `B_i = B(X_i, r_i)`, `K_i = B_0 ∪ ... ∪ B_{i-1}`.

**Lemma 1.** Let `K` be bounded and measurable, and condition on `N` having no point in `K x (0,s)`. Let `X'` be the point with time below `s` nearest to `X`, `r = |X' - X|`, `s'` its time.
(a) `ξ = s |B(X,r) \ K|` has the exponential law of mean 1.
(b) `U = s'/s` is uniform on (0,1) and independent of `X'`.
(c) Given `r`, `X'` is uniform on the part of the circle of radius `r` around `X` that is outside `K`.
(d) Given `X'` and `s'`, the points with time below `s'` form a Poisson process conditioned to have no point in `(K ∪ B(X,r)) x (0,s')`.
(e) For `K' ⊂ K` and every event `E`: `P(E | K empty) <= exp(s |K \ K'|) P(E | K' empty)`.

*Proof.* The place `X'` has density `s exp(-s |B(X,|x-X|) \ K|)` at `x` outside `K`; polar coordinates give (a) and (c). Times are uniform and independent of places, which gives (b). (d) is the independence of a Poisson process in disjoint sets. For (e), divide by `P(K empty | K' empty) = exp(-s |K \ K'|)`. ∎

## 2. The supersolution

Write heights and areas in units of the age: `v = (height) √s`, `A = s |K|`. Fix a small `η > 0`; it leaves room for curved seeds, and section 7 names its value.

For a function `f(v,A)`, nondecreasing in both variables, and `β` in (0,2) put

    Game f (v,A) = sup over K with |K| <= A of
        E[ U^(-β/2) f( √U ((1+η) v + r cos Θ), U (A + ξ) ) ;  r < v ],

where the step is taken from a point `X` at age `s = 1` with `K` empty, and `Θ` is the angle of `X' - X` with the upward direction.

**Lemma 2 (to be shown by computer).** For some `β` in (1,2) and some `η > 0` there is `f >= 1`, nondecreasing in both variables, with `f(v,A) <= C (1+v²)(1+A⁴)`, and there are finitely many levels `A_0 < A_1 < ...` such that at every `(v,A)` one of two things holds:
(game) `Game f (v,A) <= f(v,A)`, or
(cap) `A` lies above some level `A_l` and `f(v,A) >= exp(A - A_l) f(v,A_l)`.
For `A <= A_0` it is always (game).

See section 7.

**Flat seeds.** Let `h` be the distance to `I`. We call `I` *flat at scale `h_0` in an open set `Ω`* if for every `X` in `Ω` with `0 < h(X) <= h_0` there is a unit vector `n` with

    h(X + r e) <= (1+η) h(X) + r e·n     for all unit vectors e and 0 < r < h(X).

A straight line has this with `η = 0`. If a disc of radius `R` inside `I` touches the boundary of `I` at the point nearest to `X`, then, with `h = h(X)` and `n` the radial direction, `h(X+re) <= h + r e·n + r²/(2R)`, so `h_0 = 2ηR` works. For an arc of class C^{1,1} with curvature at most `1/R` the last term is at most `r²/R`, near inner points of the arc, and `h_0 = ηR` works.

**Proposition 3.** Let `I` be flat at scale `h_0` in `Ω`, let `s >= S`, let `K` be bounded and empty up to time `s`, and `X` in `Ω` at height `y <= h_0`. Let `E_S` be the event that, up to the first index `m` with `s_m <= S`, all points `X_i`, `i < m`, lie in `Ω` at height at most `h_0`, and `r_i < h(X_i)`. Then

    P(E_S) <= (s/S)^(-β/2) f(y √s, s |K|).

*Proof.* Let `P_n` be the probability of `E_S` with `m <= n`. We show the bound for `P_n`, for all `(X,s,K)` at once, by induction on `n`. The index `m` is finite almost surely, so `P_n` increases to `P(E_S)`. The bound makes sense for `s <= S` too, and is trivial there, because the right side is at least 1. So let `s > S`; then `P_0 = 0`. Let `v = y√s`, `A = s|K|`.

If (game) holds at `(v,A)`: by Lemma 1 (d) and the induction hypothesis at time `sU`,
`P_n <= E[ (sU/S)^(-β/2) f( h(X') √(sU), sU |K ∪ B(X,r)| ) ; r < y ]`. Here `s|K ∪ B(X,r)| = A + ξ`, and `h(X')√s <= (1+η)v + r√s cos Θ` by flatness. After scaling to age 1 this is at most `(s/S)^(-β/2) Game f(v,A) <= (s/S)^(-β/2) f(v,A)`.

If (cap) holds with the level `A_l`: take `K' ⊂ K` with `s|K'| = A_l`. By Lemma 1 (e), `P_n(X,s,K) <= exp(A - A_l) P_n(X,s,K')`. At `(v,A_l)` we have (game) or a (cap) to a lower level, and after finitely many such moves (game) holds. ∎

## 3. Displacement

**Lemma 4.** For every `m` there is `C_m` with `E[(√S Σ_{i: s_i > S} r_i)^m] <= C_m` for all `s > S`, for the line from `(p,s)` with nothing explored.

*Proof.* `G_i = s_i |K_{i+1}|` satisfies `G_i = ξ_i + (s_i/s_{i-1}) G_{i-1}`, so `G_i = Σ_{j<=i} ξ_j s_i/s_j`, where the `ξ_j` are independent exponential variables, independent of the times, and `log(s/s_i)` are the points of a Poisson process of rate 1. Since `π r_i² <= |K_{i+1}| = G_i/s_i`, the indices with `4^k S < s_i <= 4^{k+1} S` contribute to `√S Σ r_i` at most `2^-k n_k max √G_i`, where `n_k`, their number, is at most 1 plus a Poisson variable of mean `log 4`, and `G_i <= Σ_{l>=k} 4^{1-(l-k)} Σ_{level l} ξ_j`. All moments are bounded uniformly in `k`. Sum over `k` with Minkowski's inequality. ∎

**Lemma 5.** Let `Q` be a square of side `S^(-1/2)` and `M_Q` the supremum, over all points of `N` in `Q` with time above `S`, of the length of their line until its time is at most `S`. For every `m` there is `C_m` with `P(M_Q > L S^(-1/2)) <= C_m L^-m` for all `L >= 1`.

*Proof.* Let `Q'` be the square enlarged by `L S^(-1/2)` on each side. For each `k >= 0` let `D_k` be the largest length, over points of `N` in `Q'` with time in `(4^k S, 4^{k+1} S]`, of the line until its time is at most `4^k S`. If `D_k <= c L 2^(-k/2) S^(-1/2)` for all `k`, with `c = 1 - 2^(-1/2)`, then no line from `Q` leaves `Q'` before its time is at most `S`, and `M_Q <= L S^(-1/2)`. The mean number of points at level `k` in `Q'` is at most `C L² 4^k`. By Mecke's formula and Lemma 4 at time `4^k S`, the probability that `D_k` is too large is at most `C L² 4^k C_m (c L 2^(k/2))^-m`. For `m > 4` the sum over `k` is at most `C L^(2-m)`. ∎

## 4. A drop near the seed is rarely blue

Let `x_0` be a point of `I` that is not an end or a corner. Choose `ρ > 0` such that `I` is flat at scale `4ρ` in `Ω = B(x_0,4ρ)`, `B(x_0,8ρ)` lies in `D`, and the blue seed is at distance more than `8ρ` from `x_0`. Inside `Ω`, as long as `r_i < h(X_i)`, the line in `D` is the line of the process in the whole plane (extend `N` outside `D`). If `r_i >= h(X_i)` with `X_i` in `Ω`, then `X_i`, and with it the whole line above it, is red.

**Lemma 6.** There are `β' > 1` and `C`, depending on `ρ`, such that for `p` in `B(x_0,2ρ)` at height `y > 0` and `s >= ρ^-2`

    P(a drop at p at time s is blue) <= C s^(-β'/2) (1 + y² s).

*Proof.* Let `S_0 = ρ^-2`. If the drop is blue, then `r_i < h(X_i)` as long as the line is in `Ω`. Either the event `E_{S_0}` of Proposition 3 happens, or the line leaves `Ω` in a step from a time in `(S, 4S]`, `S = 4^j S_0`, `j >= 0`. In the second case `E_{4S}` happens (trivially if `s <= 4S`), and the length of the line down to time `S` is at least `2ρ = 2·2^j S^(-1/2)`. By Hölder's inequality, Proposition 3 and Lemma 4 the probability is at most

    C (s/4S)^(-(1-ε)β/2) f(y√s,0) (C_m 2^(-jm))^ε.

Take `ε` with `β' = (1-ε)β > 1`, then `m` large, and sum over `j`. Finally `f(v,0) <= C(1+v²)`. ∎

## 5. Proof of the theorem

*Points that are not ends or corners.* Let `x_0`, `ρ` be as in section 4. For `j` large cover the set of points of `B(x_0,ρ)` with height in `[2^-j, 2^(1-j))` by at most `C 2^j` squares of side `2^-j`. Let `Q` be one of them, `S = 4^j`. Suppose a blue drop ever falls into `Q`. Follow its line down to the first time that is at most `S`. Either `M_Q > ρ/4`, or there is a blue drop with time at most `S` within distance `M_Q` of `Q`. In the second case let `L >= 1` be the smallest power of 2 with `M_Q <= L 2^-j`. Then `L 2^-j <= ρ/2` for `j` large, and all points within distance `L 2^-j` of `Q` lie in `B(x_0,2ρ)`, because `Q` meets `B(x_0,ρ)` and has diameter less than `2·2^-j`. So Lemma 6 applies to them. For every such `L` the mean number of blue drops with time at most `S` within distance `L 2^-j` of `Q` is, by Mecke's formula and Lemma 6, at most

    C (L 2^-j)² [ ρ^-2 + ∫_0^S s^(-β'/2) (1 + 25 L² 4^-j s) ds ]  <=  C L⁴ 2^(-jβ'),

because `1 < β' < 2` and all these places have height at most `5 L 2^-j`. (Drops at height 0 lie in `I` itself and are red.) By Hölder's inequality and Lemma 5,

    P(a blue drop ever falls into Q) <= P(M_Q > ρ/4) + Σ_L (C_m L^-m)^ε (C L⁴ 2^(-jβ'))^(1-ε) <= C 2^(-jβ''),   β'' = (1-ε)β' > 1.

The sum over the `C 2^j` squares and over `j` is finite. By Borel and Cantelli only finitely many of all these squares ever contain a blue drop. So blue keeps a positive distance from `I` in the ball `B(x_0,ρ/2)`.

*Ends, corners, isolated points.* Let `e` be one of these finitely many points of `I`. We show that almost surely some ball around `e` contains no blue drop. Lemma 2 is not needed here. For a single red point this is due to Preater (2009, proof of Theorem 2); see also Basdevant, Blanc, Curien and Singh (2023, Remark 2.2). The following argument allows every compact blue seed.

Let `R` be so small that `B(e,R)` lies in `D` and contains no point of the blue seed. Let `b` be a large constant and `S = b R^-2`. Consider two events.
(E1) No drop with time at most `S` falls into `B(e,R)` outside `B(e,R/3)`.
(E2) Every line that starts in `B(e,R/6)` at a time above `S` has length at most `R/6` until its time is at most `S`.

*On E1 and E2 every drop in `B(e,R/6)` is red.* By E1 the drops in `B(e,R)` with time at most `S` all lie in `B(e,R/3)`. Such a drop is at distance at most `R/3` from the red seed `e` and more than `2R/3` from everything outside `B(e,R)`, so its nearest coloured point is a red seed or an earlier drop in `B(e,R/3)`. By induction in time all these drops are red. Now take a drop in `B(e,R/6)` with time above `S`. By E2 its line stays in `B(e,R/3)` until its time is at most `S`, and there the blue seed is never the nearest point, since `e` is nearer. So either a red seed is nearer than the next drop at some step, or the line reaches a drop in `B(e,R/3)` with time at most `S`, which is red. In both cases the drop is red.

*The probability is at least some `c > 0` that does not depend on `R`.* E1 depends only on the drops outside `B(e,R/3)`. E2 depends only on the drops inside, because a line from `B(e,R/6)` of length at most `R/6` explores only discs inside `B(e,R/3)`. So they are independent, and `P(E1) = exp(-8πb/9)`. Cover `B(e,R/6)` by `C b` squares of side `S^(-1/2) = R b^(-1/2)`. By Lemma 5 with `m = 4` and `L = √b/6`, E2 fails with probability at most `C b · b^-2 = C/b`, which is at most 1/2 if `b` is large.

*Zero or one.* Let `R_n = 3^-n`. The event that E1 and E2 hold for infinitely many `R_n` is determined, for every `k`, by the drops in `B(e,R_k)`. The drops in the rings `B(e,R_k) \ B(e,R_{k+1})` are independent for different `k`. By Kolmogorov's 0-1 law the event has probability 0 or 1, and its probability is at least `c`. So it is 1.

So every point of `I` has a neighbourhood in which blue keeps a positive distance from `I`. Finitely many of them cover the compact set `I`. ∎

**Seeds that touch the edge.** *Let `D` be the open unit square. Let `I` be a finite union of segments and closed discs in the closed square, for example its whole edge, and let the blue seed be a compact subset of the closed square disjoint from `I`. Then almost surely the closure of all blue drops is disjoint from `I`.*

*Proof.* All but finitely many points of `I` are inner points of `I`, or have a neighbourhood in which `I` is a segment, or a disc whose boundary passes through the point. The exceptions are ends, corners, points where two pieces meet without one containing the other nearby, and points where a disc touches the edge. An inner point of `I` has a neighbourhood in which all drops are red.

The proof above is local. It gives a neighbourhood free of blue drops near `I` for every point of `I` in the open square. There remain the points of `I` on the edge.

*An inner point `x_0` of a segment, near which `I` is this segment.* The square is convex and lies on one side of the line through the edge that contains `x_0`, so the segment lies in this edge, and `x_0` is not a corner of the square. Choose `ρ` as in section 4 and so small that `I` is this segment in `B(x_0,8ρ)`, but ask only that the half of `B(x_0,8ρ)` on the inner side of `I` lies in `D`. As long as a line of ancestors of a drop in `D` stays in `B(x_0,4ρ)` and `r_i < h(X_i)`, the discs `B(X_i,r_i)` do not reach `I`, so they lie in this half and hence in `D`. So the line in `D` is again the line of the process in the whole plane, and sections 4 and 5 apply word for word to the drops in `D`.

*The exceptions on the edge.* There are finitely many such points `e`. The argument uses only that `e` belongs to `I`, so further pieces of `I` through `e` do no harm. For the whole edge they are the four corners. Let `D'` be the half-plane or the quadrant that agrees with `D` near `e`, and let `R` be so small that `D'` and `D` agree in `B(e,R)` and that `B(e,R)` contains no point of the blue seed. Extend the drops in `D ∩ B(e,R)` to a Poisson process on `D' x (0,∞)`, and consider the lines of this process. Lemma 1 holds with all areas replaced by the areas of the parts in `D'`. For `x` in `D'` the part of `B(x,r)` in `D'` has area at least `π r²/4`, because `D'` contains the translate of a quadrant with its corner at `x`. So in the proof of Lemma 4 one has `π r_i²/4 <= G_i/s_i`, with the same recursion for `G_i`, and Lemmas 4 and 5 hold for `D'` with other constants. Now the argument for ends and corners applies with `B(e,·)` replaced by its part in `D'`: E1 and E2 are independent, `P(E1) >= exp(-8πb/9)`, E2 fails with probability at most `C/b`, and the drops in the rings are independent. ∎

## 6. What the proof does not give

* Nothing about curves or double points of the border.
* It uses the plane: in dimension `d` a hyperplane needs an exponent above `d - 1`.
* The exponent `β` is not sharp. In a simulation of `10^8` lines, height 1 is reached from height `δ` with probability about `δ^2.07`.

## 7. The computer check of Lemma 2

**The opponent.** Let `ξ(r)` be the free area and `a(r)` the blocked area in the disc of radius `r` around `X`, so `π r² = ξ + a` and `0 <= a <= A`, with `a` nondecreasing. The free fraction of the circle is `c = dξ/(dξ + da)`. Put

    g(y,B) = E[ U^(-β/2) f(y√U, U B) ] = ∫_0^1 2 w^(1-β) f(y w, B w²) dw.

Since `g` is nondecreasing in `y`, the worst free part of the circle is an arc around the top. So `Game f(v,A)` is at most the supremum over nondecreasing `a(ξ)`, jumps allowed, of

    ∫ e^(-ξ) T(ξ, c) dξ over r < v,   T = mean of g((1+η)v + r cos(πt), A + ξ) over 0 < t < c.

**The grid.** `v_i = 0.05 q^i`, `A_j = 0.02 q^(2j)`, up to about 16 and 24. On each cell `f` is constant. For `v` or `A` beyond the grid `f = f* = K (v²+9)(1+(A/4)⁴)`. The program also checks `f <= f*` on the grid. Since both options are monotone in `(v,A)`, it is enough to check the upper corner of each cell. At corners `g` is computed exactly, because `v_i w` and `A_j w²` move together along the diagonal of the grid.

**The optimum.** Let `V(ξ,a)` be the best value from `ξ` on, if the area `a` is already blocked. It is nonincreasing in `a`, because the opponent may block a whole ring. Going backward over intervals `[ξ_k, ξ_{k+1}]` and from `a_e` to `a'` in `[a_lo, a_hi)`,

    V(ξ_k, a_e) <= max over lo of  (e^(-ξ_k) - e^(-ξ_{k+1})) T* + V(ξ_{k+1}, a_lo),

where `T*` is `T` with the largest `B`, the largest `r` where the cosine is positive and the smallest where it is negative, and with `c = 1/(1 + (a_hi - a_e)/(1 - e^(ξ_k - ξ_{k+1})))`. This choice of `c` is Jensen's inequality: with `x = da/dξ` the function `T(1/(1+x))` is concave in `x`, being the perspective of a concave function, and the mean of `x` under the density proportional to `e^(-ξ)` is at most `(a_hi - a_e)/(1 - e^(ξ_k - ξ_{k+1}))`. All other roundings also go up, with one exception, which comes next.

**What is cut off.** The program ignores `ξ > 80`. This rounds down, so it needs a bound. Once `f <= f*` is checked, `g(y,B) <= 2/(2-β) f*(y,B)`. At a corner of the grid `A <= 24` and `y <= (2+η) v <= 33`, so the ignored part is at most

    2/(2-β) · K · 1100 · ∫_80^∞ e^(-ξ) (1 + ((24+ξ)/4)⁴) dξ  <=  2.1 · K · 1100 · 5·10^5 · e^-80  <  10^-23     for K <= 300, β <= 1.04.

The margin below is `10^-6 f`, which is at least `10^-6`. In the two integrals for the region outside the grid the ignored part is below `10^-27`, while the values stay below 0.95.

**Outside the grid.** For `A > A_max` use `r < v`, for `v > v_max` use `r <= √((A+ξ)/π)`. Both reduce to one integral over `ξ`, monotone in the variable that is unbounded.

**What counts as success.** The program tries functions `F` and computes from each the function `N` = maximum of 1 and the smaller of the two options, where (game) is computed from `F` and (cap) from `N` itself. How `F` was found does not matter. If `N <= (1 - 10^-6) F` everywhere, take `f = N (1 + 10^-8)(1 + 10^-12 j)` on the cells with index `j` in the direction of `A`. It is still at most `F`, and what the program computes is monotone in the function. So `Game f` is at most the computed value, up to the rounding errors and the part that is cut off, and the first factor makes up for both. The second factor makes up for the rounding errors in (cap). So `f` is a function as in Lemma 2. Besides this, `f <= f*` on the grid and both ratios outside the grid below 1 are needed.

**Rounding errors of the machine.** All numbers are positive. The only differences are `e^(-ξ_k) - e^(-ξ_{k+1})`, `1 - q^(-(2-β))` and differences of neighbouring entries of running sums. The first is the worst; its relative error stays below `10^-10`. So the relative error of each value is below `10^-9`, and the margin is `10^-6`.

**Result: the check succeeded once; an independent program has not repeated it yet.** The program is `experiments/aldous-safe-margin/cert.c`, started with `run-fine.sh`: `β = 1.005`, `η = 0.0005`, `K = 100`, `q = e^0.0167`, 346 x 213 cells, `v_max = 15.891`, `A_max = 23.778`. After 32 passes `N <= 0.999987 F` everywhere, where `(1 - 10^-6) F` is needed. The largest value of `N/f*` is 0.3332. The two ratios outside the grid are 0.8708 and 0.9040. The number 0.999987 is not the growth factor: the program stops as soon as the inequality holds everywhere, so it is always just below 1. The growth factor of this rounded-up version was about 0.95. The room of `1.3·10^-5` is far above the machine error estimated above. That estimate was made by hand, the program does not use interval arithmetic. Two coarser grids had failed before, because rounding up cost too much: `q = e^0.05` gave 1.07 and `q = e^0.025` gave 1.00. Without rounding up and with `η = 0`, the growth factor is 0.86 at `β = 1` and 0.91 at `β = 1.25`.
