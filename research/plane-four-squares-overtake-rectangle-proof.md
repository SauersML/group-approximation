---
rg: 2
id: plane-four-squares-overtake-rectangle-proof
kind: route
title: Price each piece separately - a square if it fits into a window, a strip if it does not
target: plane-four-squares-overtake-rectangle
requires: []
---
## 0. Notation

A box set is a finite union of closed rectangles of positive area with sides parallel to the axes. The lines through all sides cut it into cells of a grid, in general with unequal spacing. Its components are taken with respect to common edges of these cells, so the boundary length of a box set is the sum over its components. If all cells can be taken from a grid of equal squares, we call it a grid set. Statements about lines are meant for all lines that contain no side. A window is an axis-parallel unit square.

For a box set E let p(E) = P(E)/2 be half of its boundary length. For a vertical line at x let f(x) = |E_x| be the length of the section and n(x) the number of its intervals; for a horizontal line at y let g(y) and n'(y) be the same. Put V = ∫ n(x) dx and H = ∫ n'(y) dy. Horizontal edges have total length 2V and vertical edges 2H, so p = V + H. Moreover

(1) f <= H, and the total variation of f is at most 2H (each horizontal section of 1_E has variation 2n'(y)). In particular f(x1) - f(x2) + f(x3) <= H for x1 < x2 < x3. The same holds for g and V.

Throughout, 1/4 <= c < 1, every window contains at most c of the area of E, and the area of E is 1. A component has area A = kc. It is called small if k <= 1 and large if k > 1.

A component whose projections have lengths a and b satisfies V >= a, H >= b (the projections of a component are intervals) and A <= ab, so p >= a + b >= 2 sqrt(A).

## 1. A large component in a unit strip costs at least a strip

**Lemma 1.** Let E be a component of area A = kc, c < A <= 1, that fits into a strip of width 1, and let every window contain at most c of it. If c >= 3 - 2 sqrt 2, then p(E) >= c + k.

Proof. Let the strip be horizontal and let (0,a) be the projection to the x-axis. For each x some window contains E ∩ ([x,x+1] x R); so ∫ f over every interval of length 1 is at most c. In particular a > 1.

*If a >= k:* by (1), A <= aH, so p >= a + A/a. The function t + A/t is increasing for t >= sqrt(A), and k = A/c >= sqrt(A) because sqrt(A) >= A > c. So p >= k + A/k = k + c.

*If a < k:* write a = n + r with an integer n >= 1 and 0 < r <= 1. For j = 0,...,n the complement of [j,j+r] in [0,a] consists of n intervals of length 1. So ∫ f over [j,j+r] is at least m := A - nc, and m > rc as A = kc > ac. This integral is also at most c, so r < 1. The interval [j,j+1] has integral at most c, so ∫ f over [j+r,j+1] is at most c - m, for j = 0,...,n-1. Put h = m/r and t = (c-m)/(1-r); then h > c > t and c = rh + (1-r)t. There are points in the n+1 intervals [j,j+r] where f >= h and, between them, points in the n intervals [j+r,j+1] where f <= t. So the variation of f is at least 2(n+1)h - 2nt, and by (1) H >= (n+1)h - nt. With k = n + rh/c and h - c = (1-r)(h-t),

    p - k - c >= (n + r) + (n+1)h - nt - n - rh/c - c
              = (h-c)(1 - r/c) + n(h-t)
              = (h-t) [ n - (1-r)(r-c)/c ].

Finally (1-r)(r-c) <= (1-c)²/4 <= c <= nc, because (1-c)² <= 4c holds for c >= 3 - 2 sqrt 2. ∎

Remark (dumbbells). The bound on c is needed. Let c < 3 - 2 sqrt 2 and r = (1+c)/2. Take two rectangles of width r and height h at distance 1 - r, joined by a bar of height t < h, with rh + (1-r)t = c. Each window contains at most c, and the computation above, with n = 1 and equality everywhere, gives p < k + c. This happens only for A < 1. If A = 1 and a < k, then m <= c gives nc >= 1 - c > (1-c)²/4 >= (1-r)(r-c), so p > k + c for every c; and the case a >= k does not use the bound on c.

## 2. A large component of any shape, if k <= 2

**Lemma 2.** Let E be a component of area A = kc with c < A <= 1 and k <= 2, both of whose projections are longer than 1, and let every window contain at most c of it. Then p(E) >= c + k.

Proof. Let the projections be (0,1+u) and (0,1+v) with u, v > 0. Suppose p < c + k and put Δ = c + k - 2. Write V = 1 + u + α and H = 1 + v + β with α, β >= 0. Then

    u + v + α + β < Δ <= c < 1.

So u, v < 1. Let F be the area of E over [0,u] and [1,1+u] together. By (1) and averaging there are x1 in [0,u], x3 in [1,1+u] and x2 in [u,1] with f(x1) + f(x3) >= F/u and f(x2) <= (A-F)/(1-u). (Take points where f is at least, or at most, its mean on the interval.) Hence F/u - (A-F)/(1-u) <= H, that is

    F <= u(1-u)H + uA.

In the same way the area F' of E in the rows [0,v] and [1,1+v] is at most v(1-v)V + vA.

Now average over the four windows in the corners of the box [0,1+u] x [0,1+v]. The area of E outside a corner window is at most the area over one of the two outer column intervals plus the area in one of the two outer row intervals, and each of these occurs for two of the four windows. So some corner window misses at most (F+F')/2, and as it contains at most c,

    A - c <= (F + F')/2 <= (1/2)[ u(1-u)(1+v+β) + v(1-v)(1+u+α) + (u+v)A ].

Put σ = u + v. Then u(1-u)(1+v) + v(1-v)(1+u) = σ - σ² + uv(4-σ) <= σ - σ² + (σ²/4)(4-σ) = σ - σ³/4 <= σ, and u(1-u), v(1-v) <= 1/4. As A <= 1,

    A - c <= (1/2)[ (1+A)σ + (α+β)/4 ] <= σ + α + β < Δ.

But A - c - Δ = c(k-1) - (c+k-2) = (2-k)(1-c) >= 0, a contradiction. ∎

## 3. Adding up

**Proposition 3.** Let E be a box set of area 1 with at most c in every window, 1/4 <= c < 1. Suppose that every component fits into a strip of width 1 or has area at most 2c. (For c >= 1/2 this is always true.) Let n = floor(1/c) and S_n(c) = n sqrt(c) + sqrt(1-nc). Then P(E)/4 >= min(R(c), S_n(c)).

Proof. Let the components have areas k_i c, so sum k_i = 1/c. Every large component has p >= c + k_i: by Lemma 1 if it fits into a strip of width 1 (note 1/4 > 3 - 2 sqrt 2), and by Lemma 2 otherwise, since then k_i <= 2. A small one has p >= 2 sqrt(k_i c) = k_i + sqrt(k_i)(2 sqrt(c) - sqrt(k_i)) >= k_i, because sqrt(k_i) <= 1 <= 2 sqrt(c); for c > 1/4 this is strict.

If there is a large component, then P(E)/2 >= sum k_i + c = 1/c + c = 2R(c); for c > 1/4 this is strict if there is a second component. The same holds if a small component has a projection of length a > 1: then p >= a + A/a >= 1 + A = 1 + kc >= k + c, because t + A/t is increasing for t >= sqrt(A) and (1-k)(1-c) >= 0.

If all components are small, P(E)/2 >= 2 sum sqrt(A_i) with 0 < A_i <= c and sum A_i = 1. If two of the A_i are smaller than c, moving area from the smaller to the larger one, until one of them is 0 or c, lowers the sum, because sqrt is strictly concave. So the sum is least when at most one A_i is smaller than c, and then it is S_n(c). ∎

**Comparison.** Let s = sqrt(c) and κ = 1/c - n in [0,1). Since 1/c = n + κ and sqrt(1-nc) = s sqrt(κ),

    2S_n(c) - 2R(c) = n(2s-1) - (sqrt(κ) - s)².                                    (2)

- *n = 1, 1/2 < c < 1.* Positive. If sqrt(κ) >= s, then (sqrt(κ)-s)² <= (1-s)² < 0.09 < 0.41 < 2s-1. If sqrt(κ) < s, we need sqrt(κ) > s - sqrt(2s-1) = (1-s)²/(s + sqrt(2s-1)); and indeed sqrt(κ) = sqrt(1-s²)/s > (1-s)/s > (1-s)²/s.
- *n = 2, 1/3 < c <= 1/2.* Positive. Here (sqrt(κ)-s)² <= s², because 0 <= sqrt(κ) < 1 < 2s, and 2(2s-1) - s² = 2 - (2-s)² > 0 for s > 2 - sqrt 2 = 0.5857.... For the remaining s in (0.577, 0.586) we have κ = 1/s² - 2 > 0.91, so 0 < sqrt(κ) - s < 0.43 and (sqrt(κ)-s)² < 0.19 < 0.30 < 2(2s-1).
- *n = 3, 1/4 < c <= 1/3* (at c = 1/3 put κ = 0; at c = 1/4 the formula with κ = 1 gives the four equal squares). Let Ω(s) = 3(2s-1) - (sqrt(κ)-s)² with κ = 1/s² - 3. Ω(1/2) = -1/4. As long as sqrt(κ) > s, Ω is strictly increasing. sqrt(κ) = s happens at s0 = 0.5502..., where Ω = 3(2s0-1) > 0.3. For s in [s0, 0.551], 0 <= s - sqrt(κ) < 0.01, so Ω > 0. For s >= 0.551, (sqrt(κ)-s)² <= s² < 3(2s-1), because s² - 6s + 3 is decreasing there and negative at 0.551. So Ω has exactly one zero s*, it lies in (1/2, s0), and S_3 < R for c < c* = (s*)², S_3 > R for c > c*.

At s*, sqrt(κ) = s + sqrt(3(2s-1)). Squaring gives 1/s² - s² - 6s = 2s sqrt(6s-3), and squaring again s^8 - 12s^7 + 48s^6 - 2s^4 - 12s^3 + 1 = 0. The numbers on the claim page are computed from S_3 = R by bisection with 40 digits (turn.py).

## 4. Proof of the theorems

R is strictly decreasing on (0,1), and S_3 is strictly decreasing on [1/4,1/3], since S_3' = (3/2)(c^(-1/2) - (1-3c)^(-1/2)) < 0 for 1 - 3c < c. The equation R(c) = 1 + ε has in (0,1] the solution c = 1 + ε - sqrt(2ε+ε²), and then 2(1-c) = 2(sqrt(2ε+ε²) - ε).

**Theorem 2.** Let E be as in the theorem, with ε < 1, and let c be its largest overlap with a window; it exists by continuity. If c < 1/4, then every window contains at most 1/4 and Proposition 3 with 1/4 in place of c (a component of area at most 1/2 has area at most 2/4) gives 1 + ε >= min(R(1/4), S_4(1/4)) = min(17/8, 2) = 2, a contradiction. So c >= 1/4, hence 1/2 <= 2c, and for c < 1, by Proposition 3 and (2), 1 + ε >= R(c) if c >= c*, and 1 + ε >= S_3(c) if 1/4 <= c <= c*. As both functions are decreasing and agree at c*: if ε <= ε*, then c >= R^(-1)(1+ε); if ε* <= ε < 1, then c >= S_3^(-1)(1+ε). This is the upper bound for dist(E) = 2(1-c).

It is attained. A window meets the rectangle with sides 1/c and c in area at most c. Four squares of side at most 1 whose mutual distance is at least 1 in one of the coordinates do not meet the same open window, so the largest overlap is the area of the largest square, c.

**Equality.** Let ε* be the excess and E as in Theorem 2 with the largest distance, so c = c* and equality holds in Proposition 3. Either there is just one component. It has area 1, so it fits into a strip of width 1, and equality holds in Lemma 1. In its proof the case a < k is strict (as c* > 3 - 2 sqrt 2 and h > t), and in the case a >= k equality forces a = k, H = c and f <= H = c with integral kc; so f = c throughout, all horizontal sections are single intervals of full length, and E is the rectangle. Or all components are small, each with p = 2 sqrt(A_i), so squares, three of area c* and one of area 1 - 3c*. So exactly these two shapes occur, up to the positions of the squares and a quarter turn.

**Theorem 1.** By Proposition 3 and the comparison above,

(3) if every window contains at most c' of a grid set of area 1, and 1/2 <= c' < 1, then P/4 >= R(c').

Let E be measurable of area 1 with finite boundary length, and c its largest overlap with a window. If c = 1, the distance is 0. Let c < 1. There are grid sets E_j with |E_j Δ E| -> 0 and limsup P(E_j) <= P(E). Namely, for η > 0 and a shift of the square grid of side η let E_η be the union of the cells whose centre lies in E; for almost every shift these are finitely many. For a random shift the mean m(η) of |E_η Δ E| tends to 0 with η, because translations are continuous in L^1. On a line of cell centres the number of changes between E and its complement is, for almost every shift, at most the number of essential boundary points of E on that line, so the mean of P(E_η) is at most P(E). By Markov's inequality |E_η Δ E| > sqrt(m(η)) has probability at most sqrt(m(η)), and P(E_η) <= (1+λ)P(E) has probability at least λ/(1+λ) for λ > 0. So for small η one shift has both properties; let λ tend to 0 slowly. (This is Section 5 of lattice-edge-stability-linear-in-dimension-proof.)

Scale the E_j to area 1; the factors tend to 1. The largest overlaps of the E_j tend to c. So for every c' < 1 with c' >= 1/2 and c' > c, (3) gives P(E)/4 >= R(c'). Letting c' tend to max(c,1/2) we get 1 + ε >= R(max(c,1/2)).

If c >= 1/2, this is ε >= R(c) - 1 = (1-c)²/(2c), which is d²/(8-4d) for d = 2(1-c). If c < 1/2, it says ε >= R(1/2) - 1 = 1/4. So ε < 1/4 implies c >= 1/2 and c >= R^(-1)(1+ε), the upper bound of the theorem. The rectangle with sides c and 1/c attains it. ∎
