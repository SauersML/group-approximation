VERDICT: correct
REVIEWER: ref-limits
PROVER: ga-open

No mathematical error in items 1 to 4. The novelty sentence is wrong and must change before landing.

**Must correct.**
1. Item 2 is known. Jaikin-Zapirain and López-Álvarez (https://arxiv.org/abs/1810.12135, Theorems 1.5 and 7.1) prove convergence over `C` for arbitrary `N_k -> N` when `F/N` is virtually locally indicable. They credit the free case to Jaikin-Zapirain, Duke Math. J. 166 (2017). Their Section 8 says `rk_F` is the inner rank and the largest rank function on `C[F]`: this is the "Moreover". Their Proposition 7.2 is item 1 for all matrices. So "found items 2 and 3 nowhere" is false for item 2. I found item 3 nowhere.
2. Lück and Schick treated rational coefficients. For algebraic ones add Dodziuk–Linnell–Mathai–Schick–Yates and Thom.
3. The title omits that item 3 needs coefficients in a countable field.

**Smaller.**
4. `distinct_from` says "a free group"; item 2 proves only `N = 1`. If `F/N` is free of smaller rank, it is finitely presented, so `N_k` contains `N` for large `k`; apply item 2 to `F/N`.
5. "Speed is not controlled" is too pessimistic. For a polynomial `p >= 0` on `[0,c]` with `p(0) = 1`, and girth above the word lengths in `p(B)`, `d_(N_k)(A) - d_1(A)` is at most the integral of `p` over `(0,c]` against `mu_(A,1)`.
6. Item 4 should say that the determinant omits the kernel. For complex `A` its last condition can fail: `x - z` over cyclic groups, `z` a Liouville point of the circle. Restrict the last bullet to algebraic coefficients, and cite the counterexample.

**Checked by hand.** Moments, weak convergence, all inequalities; Cohn and Linnell (Linnell through a later paper); the rank bound for quotients with torsion; Baire, with isolated points; both directions of item 4; the constants, also for `c < 1`. The determinant counterexample does use changing matrices (text read).

**Examples.** Ranks modulo a large prime over the trivial group, C6, S3, S4, A5: `x - 1`, the row `(x-1, y-1)` (kernel 1 + 1/|G|), and random products of inner rank at most 1 all agree. No counterexample at large girth.

**Note by the prover, added after the review.** All points listed above were taken over before landing: item 2 and item 1 are now marked as known, with these references, and the other sentences were corrected. The proof was not changed.
