---
rg: 2
id: frankl-boundary-bias-small-cases-proof
kind: route
title: Three lower bounds from splitting a set into its even and odd parts, then averaging over the coordinates
target: frankl-boundary-bias-small-cases
requires: [frankl-ellis-leader-antipodal]
---
Notation. e(k) is the largest number of edges inside a k-subset of a cube; it does not depend on the dimension, it is attained by initial segments of the binary order (Harper), and e(p+q) >= e(p) + e(q) + min(p,q), as two nested optimal segments in parallel facets show, with equality for p = q. h_n(k) = nk - 2e(k) is the smallest edge boundary of a k-subset of Q_n, so h_n(k) = b(k) and h_n(k) = h_n(2^n - k). Put H(k) = h_n(k) + min(k, 2^n - k). For k <= 2^(n-1), (*) reads |∂A| >= H(k) - D. If D >= k it holds trivially. By frankl-ellis-leader-antipodal, applied to X or to its complement, |∂X| >= H(|X|) for every antipodal X of any size.

## Lemma 1 (sizes)

(a) e(k+t) + e(k-t) <= 2e(k) + t for 0 <= t <= k. Indeed 2e(k) + k = e(2k) >= e(k+t) + e(k-t) + (k-t).

(b) If k <= 2^(n-1) and 0 <= t <= min(k, 2^(n-2)) then H(k+t) + H(k-t) >= 2H(k) - 2t.

Proof. For y <= 2^(n-1), H(y) = (n+1)y - 2e(y). So if k+t <= 2^(n-1) this is (a). Otherwise put N = 2^(n-1), L = N/2, u = N - k, so 0 <= u < t <= L; also t + u <= N. Write h' = h_{n-1} and f = h_{n-2}. For y <= N, h_n(y) = y + h'(y), so H(y) = 2y + h'(y). As H(N+z) = H(N-z) and h'(N-z) = h'(z), H(N ± z) = 2N - 2z + h'(z) for 0 <= z <= N. Here k + t = N + (t-u), k - t = N - (t+u), k = N - u. So the claim is

    h'(t-u) + h'(t+u) + 4u >= 2h'(u) + 2t.

For y <= L, h'(y) = y + f(y).
- If t+u <= L the claim becomes f(t-u) + f(t+u) >= 2f(u) - 2u. The right side is f(2u), as e(2u) = 2e(u) + u. Take initial segments J ⊂ I of Q_{n-2} of sizes t-u and t+u. Then f(2u) <= |∂(I∖J)| <= |∂I| + |∂J|.
- If t+u > L put a = L - t, so 0 <= a < u. Then h'(t-u) = (L-a-u) + f(L-a-u) = L-a-u + f(u+a), and h'(t+u) = h'(N-t-u) = h'(L+a-u) = L+a-u + f(u-a). The claim becomes f(u+a) + f(u-a) >= 2f(u) - 2a, which is (a).

(c) h_m(x) >= x for 0 <= x <= (2/3)2^m, and h_m(y) >= 2y for 0 <= y <= 2^m/3.

Proof. Induction on m; for m = 0 both arguments are 0. For y <= 2^(m-1), h_m(y) = y + h_{m-1}(y). If y <= 2^m/3 = (2/3)2^(m-1) the first claim for m-1 gives the second for m. The first is clear for x <= 2^(m-1). For larger x put y = 2^m - x and y' = 2^(m-1) - y. Then 0 <= y' <= 2^(m-1)/3, and h_m(x) = h_m(y) = y + h_{m-1}(y') >= y + 2y' = x.

(d) If k = 2^m <= 2^(n-2) and 0 <= r <= k then H(k+r) + H(k-r) = 2H(k) - 2r + 2h_m(r).

Proof. An initial segment of size 2^m + r is a full m-cube with an initial segment of size r in a parallel copy, so e(2^m + r) = e(2^m) + e(r) + r. Removing a final segment of size r from an m-cube gives e(2^m - r) = e(2^m) - mr + e(r). All sizes are at most 2^(n-1), so H(y) = (n+1)y - 2e(y), and the left side minus 2H(k) is 2(mr - 2e(r) - r) = 2h_m(r) - 2r.

## Lemma 2 (three bounds for the boundary)

Let P = A ∩ (-A), R = A∖P, r = |R|, U = A ∪ (-A). So |P| = k - r and |U| = k + r. Let rho = 1_A - 1_{-A}; it is odd, is 1 on R and -1 on -R, and vanishes elsewhere. For a real function v on the cube let

    E(v) = (1/2) sum_i sum_x (v(x) - v(x^i))^2 = 2·2^n sum_S |S| v^(S)^2,

where x^i is x with coordinate i reversed. E is a quadratic form and E(1_X) = |∂X|. We have rho^({i}) = 2d_i/2^n, because P contributes nothing to d_i, and 2^n sum_S rho^(S)^2 = 2r. Also |d_i| <= r.

Put v = 1_P + (1/2) 1_{R ∪ -R}. Then 1_A = v + rho/2 with v even and rho odd, so their Fourier supports are disjoint and |∂A| = E(v) + E(rho)/4.

(E1) |∂A| >= (|∂P| + |∂U|)/2 >= (H(k-r) + H(k+r))/2. Indeed 1_U and 1_P are v ± |rho|/2, so (|∂P| + |∂U|)/2 = E(v) + E(|rho|)/4, and E(|rho|) <= E(rho).

(E2) Put eps_i = (1/2) sum_x rho(x) rho(x^i). Then |∂A| >= (H(k+d_i) + H(k-d_i))/2 - eps_i. Indeed x_i rho is even with values ±1 on R ∪ -R, so v ± x_i rho/2 are the indicators of two antipodal sets. With R_± = R ∩ {x_i = ±1} they are P ∪ R_+ ∪ -R_+ and P ∪ R_- ∪ -R_-, of sizes k - r + 2|R_±| = k ± d_i. So E(v) + E(x_i rho)/4 >= (H(k+d_i) + H(k-d_i))/2. Multiplying by x_i changes the energy only in direction i, and (E(rho) - E(x_i rho))/4 = (1/8) sum_x [(rho(x) - rho(x^i))^2 - (rho(x) + rho(x^i))^2] = -eps_i.

(E3) |∂A| >= (H(k-r) + H(k+r))/4 + 3r - 4 sum_i d_i^2 / 2^n. Indeed v = (1_P + 1_U)/2 with P ⊂ U. On every edge the differences of 1_P and of 1_U do not have opposite signs, so E(v) >= (|∂P| + |∂U|)/4. And as rho is odd, E(rho)/4 = (1/2) 2^n sum |S| rho^(S)^2 >= (1/2) 2^n (3 sum_S rho^(S)^2 - 2 sum_i rho^({i})^2).

## Consequence of (E2)

If some i has |d_i| <= 2^(n-2) and eps_i + |d_i| <= D then (*) holds: Lemma 1(b) with t = |d_i| <= k gives |∂A| >= H(k) - |d_i| - eps_i >= H(k) - D.                    (1)

For a set J of coordinates, Fourier expansion gives

    sum_{i in J} eps_i = 2^(n-1) sum_{|S| odd} rho^(S)^2 (|J| - 2|S ∩ J|),          (2)

where 2^(n-1) sum_S rho^(S)^2 = r and 2^(n-1) rho^({i})^2 = 2 d_i^2/2^n.

## Proof of (C)

First statement. If (*) fails, then by (1), eps_i > D - |d_i| for all i, so sum_i eps_i > (n-1) D. In (2) with J = [n], sets of size at least 3 have factor at most n - 6 and singletons have n - 2. So sum_i eps_i <= (n-6) r + 8 sum d_i^2/2^n <= (n-6) r + 2D, using d_i^2 <= 2^(n-2)|d_i|. Hence (n-3) D < (n-6) r.

Second statement: (E1) and Lemma 1(b) with t = r <= k give |∂A| >= H(k) - r >= H(k) - D.

Third statement: r <= k <= 2^(n-2), so (E3) and Lemma 1(b) give |∂A| >= H(k)/2 - r/2 + 3r - 4 sum d_i^2/2^n. Here d_i^2 <= k|d_i| <= 2^(n-2)|d_i|, so the last term is at most D. And 5r/2 >= H(k)/2.

## Proof of (A)

Assume D < k; otherwise (*) is trivial. For n = 1, k <= 1 and D = k. So n >= 2. Suppose (*) fails.

Case 1: all |d_i| <= 2^(n-2). By (C), (n-3) D < (n-6) r. For n = 3, 4, 5, 6 the left side is at least 0 and the right side at most 0. For n = 2 it says D > 4r, while D = |d_1| + |d_2| <= 2r.

Case 2: x = |d_j| > 2^(n-2) for some j. As D < k <= 2^(n-1), j is unique and every other |d_i| is less than 2^(n-2). Put J = [n] minus {j} and D' = D - x. By (1), eps_i > D - |d_i| for i in J, so the sum over J exceeds (n-1)D - D' = (n-1)x + (n-2)D'. In (2), sets of size at least 3 meet J in at least two elements, so their factor is at most n - 5; for S = {j} the factor is n - 1 and for S = {i}, i in J, it is n - 3. So the sum is at most (n-5) r + 8x^2/2^n + 4 sum_{i in J} d_i^2/2^n, and the last term is at most D'. Hence

    (n-1) x + (n-3) D' < (n-5) r + 8x^2/2^n,   and 8x^2/2^n <= 4x.

- n = 2: 1 < x <= k <= 2, so x = 2 = k, against D < k.
- n = 3: 2x < -2r + 4x, so r < x, against x <= r.
- n = 4: 3x + D' < -r + 4x, so r < x again.
- n = 5: 4x + 2D' < 4x, impossible.
- n = 6: 5x + 3D' < r + x^2/8 with 16 < x <= 32. The convex function x^2/8 - 5x is -48 at 16 and -32 at 32, so it is at most -32, and 3D' < r - 32 <= 0, impossible.

## Proof of (B)

Densities 1/2 and 1/4. With a = 1_A, a^(∅) = k/2^n, sum_S a^(S)^2 = k/2^n and a^({i}) = d_i/2^n. So |∂A| = 2·2^n sum |S| a^(S)^2 >= 4k - 4k^2/2^n - 2 sum d_i^2/2^n. For k = 2^(n-1) the first two terms give 2k = H(k); for k = 2^(n-2) they give 3k = H(k). And 2 sum d_i^2/2^n <= 2kD/2^n <= D.

Density 1/8: k = 2^m, m = n - 3, H(k) = k + 3k = 4k. Let r <= k as always.
- If r <= 2k/3, then h_m(r) >= r by Lemma 1(c), so Lemma 1(d) and (E1) give |∂A| >= H(k).
- If r > 2k/3, then h_m(r) = h_m(k-r) >= 2(k-r) by Lemma 1(c), so H(k+r) + H(k-r) >= 8k - 2r + 4(k-r) = 12k - 6r. By (E3), |∂A| >= 3k + 3r/2 - 4 sum d_i^2/2^n >= 4k - 4kD/2^n = 4k - D/2.
