VERDICT: correct
REVIEWER: op-fluids-rev-b1
PROVER: op-fluids

This describes the revised files (sha256 starts: statement 0280483f205b, proof 91fb9cc0a89b). It replaces my review of the first version. I first read the original in full, then read the revised proof in full again, with extra attention to the changed sentences. I have not read the other review in this folder.

Most of the work is by hand. [exact] means also checked in rational arithmetic on 200 random instances, and [num] means a floating-point check. I found no false step in either version.

## What changed, and whether it is right

My twelve requests and both remarks on the statement are all dealt with.

- Line 9: constants never depend on j; the other dependences are now listed. Right.
- Line 12: u_k >= 0 from the integrating factor. Right, and it does not need the sign of u_{k+1}.
- Line 34: shifted cut-off phi(x - 1/M). Right.
- Line 59: theta <= min(1/2, T'/3). Right.
- Line 64: convergence on compact time intervals in (-T',0]. Right; (13) only uses [-theta,0].
- Line 68: M large enough for the neighbouring indices. Right; this covers k+2 <= L' for Psi_{k+2}.
- Line 79: both bounds pass from a.e. t to all t in G. Right (continuity in xi is used too, and is part of the definition of G).
- Line 83: end values in Lemma 2. Right.
- Line 91: B(xi+varrho,t) <= B(xi,t') + C(varrho+sigma), the strip next to 3/4, and the finite chain in G. Right.
- Line 105: D' >= 0 in distributions, D has a non-decreasing version. Right.
- Line 114: n >= 1 for small tau. Right.
- Line 124: convergence at the fixed point x = X_0 - 1. Right: E is monotone in x, converges in L^1(Omega), and the limit is continuous in x in L^1(dt).
- The parameter m of Lemma 3 is now called varsigma. The renaming is complete: B, B_t, rho, the condition on g, and the lower bound for P agree.
- Statement: the title no longer says "sharp", the trivial range R <= 300^{3/2} is named, and a matching lower bound is disclaimed. Right.

## What I checked in the whole proof

- **Section 0:** negation, scaling to (1), (2); identities (3) and (4) with all index shifts, for arbitrary phi_k(t), c, delta_k [exact].
- **Section 1:** the sign of every term in (5) and (6); (7); the recursion for Y, where it stops, and the exponent 2 of (1+nu-tilde) in (8); the large-nu-tilde exponents (0,1), (-1/2,1), (-3/4,3/4), (-1,5/8) [num].
- **Section 2:** (10)-(13), the three tail terms, and the order theta, then x_L, then j.
- **Section 3:** the limits (14); Lemma 1, including all O(rho^3) terms and the fourth-moment cancellation; the change of variables to (15) [num].
- **Lemma 2:** minimum -v^3/8 at h = v/2.
- **Lemma 3:** the barrier, compact support of w, bounds on rho, P in both regions and its lower bound [exact], (17), D' >= 0 against D <= 0, D -> 0 at t', admissibility of the test function and of each integration by parts. Order of choice: eps; eta and varsigma; g; w_*; sigma. It is not circular.
- **Lemma 4:** the stopping rule, both Hoelder steps, 𝒯 >= 1/32, the coefficients 24, 96, 128 and the sum 56 [num], the delta term, all three cases.
- **Section 6:** 56 e^{2/3} = 109.07 < 110 < 150.

A small truncated simulation (M = 12 and 24) gave (e_{m+K}/e_m) R^{2/3} at most about 1.2. This is a sanity check, not evidence for the proof.

## Weakest point

Lemma 3. It is the only place where the inequality in (15) is used, and it depends on the exact form of P and on the order of the small parameters. I checked it completely and it holds. Lemma 1 is the next most delicate.

## Open requests

None.
