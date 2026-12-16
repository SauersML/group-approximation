VERDICT: correct
REVIEWER: frankl-ref-small
PROVER: frankl-pr1

I read only the statement, the proof and the cited Ellis-Leader note, re-derived every line by hand, and then ran an exact integer check. I found no gap and no error.

## By hand

Notation. e(2p) = 2e(p) + p, the superadditivity of e, h_n(k) = h_n(2^n - k). H is used at sizes k + r and k + d_i that can exceed 2^(n-1). This is sound: the complement of an antipodal set is antipodal with the same boundary, and H is symmetric. I also looked up the source: Theorem 2 of Ellis and Leader has no restriction on the size. The formula |boundary| >= k + b(k) follows from it by 2F(x/2) = 2x + F(x) for x <= 1.

Lemma 1.
- (a) is right for 0 <= t <= k.
- (b) First case is (a). In the second, 0 <= u < t <= L and t + u <= N hold (the latter is t <= k), so every argument of h_(n-1) and h_(n-2) lies in its range, and the reduced claim with +4u and +2t is right. If t + u <= L, then 2u < L, so f(2u) is defined, and f(2u) = 2f(u) - 2u. If t + u > L, then a < u <= L and u + a < L, and the reduction to (a) is right. t = 0 and n = 1 (only t = 0 is allowed) are trivial. u = 0 (k = 2^(n-1)) is covered.
- (c) The induction from m - 1 to m is right in both parts, y' lies in [0, 2^(m-1)/3], and m = 0 has only the argument 0.
- (d) Both formulas for e(2^m +- r) are right, also for r = 0, r = 2^m and m = 0. All sizes are at most 2^(n-1), as needed.

Lemma 2. The normalisation of E, E(1_X) = |boundary of X|, rho^({i}) = 2d_i/2^n, 2^n sum rho^2 = 2r and |d_i| <= r are right. v is supported on even sets and rho on odd sets, so the splitting of the energy is exact. (E1) is the parallelogram law and a contraction. In (E2) the two sets are antipodal of sizes exactly k + d_i and k - d_i, and the correction is exactly -eps_i. In (E3) P is inside U, so the two differences on an edge never have opposite signs, and the constant 3r - 4 sum d_i^2/2^n is right.

(1) and (2). Here t = |d_i| <= r <= k and |d_i| <= 2^(n-2), as Lemma 1(b) needs. The coefficients r and 2d_i^2/2^n in (2) are right. The bound by n - 6 (or n - 5) times the weight of the sets of size at least 3 is an identity in the total weight, so it stays valid when n - 6 or n - 5 is negative.

(C). First statement: (n-1)D < (n-6)r + 2D, right, and strict. It is a contrapositive, so the sign of n - 3 does not matter. Second: t = r <= min(k, 2^(n-2)). Third: r <= k <= 2^(n-2), so Lemma 1(b) applies with t = r. In all three the size conditions are met. The closing remark of the statement (D < (n-6)r/(n-3) < r for n >= 7) is also right, since the strict inequality forces r > 0.

(A). n = 1 and k = 0 have D >= k. Case 1 checked for n = 2, 3, 4, 5, 6 one by one. Case 2: D < k <= 2^(n-1) makes j unique and the others smaller than 2^(n-2). The factors n - 5, n - 1, n - 3 are right for J = [n] minus {j}. The final inequality was checked for n = 2, 3, 4, 5, 6 one by one, including the values -48 and -32 at the ends for n = 6, where r <= k <= 32 is used. (n = 0 is not mentioned; there k = 0 and it is trivial.)

(B). H(k) = 2k, 3k, 4k at densities 1/2, 1/4, 1/8. The Fourier bound and the error terms D and D/2 are right. For density 1/8 the two ranges of r meet the hypotheses of Lemma 1(c), and Lemma 1(d) applies as k <= 2^(n-2). The smallest cases (n = 1 or 2 with k = 1, and n = 3, k = 1, m = 0, r = 1) work.

## By machine (exact integers, no floating point)

- Lemma 1(a), (b), (c), (d) for all sizes and all allowed t, r with n <= 9, including the two reduced forms inside the proof of (b). Equality in (b) is frequent. Outside the range t <= 2^(n-2) the inequality does fail, so the range is needed, and the proof always respects it.
- All sets for n <= 3: all sizes, (E1), the exact identity behind (E2), (E2), (E3), the full Fourier formula (2) for every J, the upper bounds on sums of eps_i used in (C) and in case 2 of (A), and the bound used in (B). Each of (E1), (E2), (E3) is attained with equality by sets with r > 0.
- All 65536 sets for n = 4: the same (without the full Fourier transform), and (*) for every k <= 8.
- 18500 random and structured sets for n = 4 to 7 (segments, threshold sets, near-antipodal sets, near-segments of the three densities), and about 6000 sets met by a descent on the gap in (*) for n = 5, 6, 7, about 100 of them in case 2. No failure anywhere. (*) also held in all of these for n = 7.
- The cited theorem for all antipodal sets with n <= 4: the bound holds and is attained at every even size.

The script does not prove (A) for n = 5, 6 or (B), (C) in general; those rest on the reading above.

## Weakest point

The proof depends entirely on the Ellis-Leader theorem, which I checked for wording and for n <= 4 but did not re-prove. Inside the proof the most delicate step is Lemma 1(b) for k + t > 2^(n-1), where two folds of the cube are used and the inequality is false just outside the stated range. It is correct as written. A small matter of presentation only: "equality for p = q" in e(p+q) is stated without a reason (an initial segment of size 2p is an initial segment of size p times an edge).
