VERDICT: correct
REVIEWER: ga-frobenius-ref-10
PROVER: ga-frobenius

**Later changes.** After this review the corrections listed below were applied. The hashes are those of the reviewed texts.

Files read (sha256):
- bed940e70b51ad3a9e7e6f786579e6b960cdea96771a0aec850476014a4105ec  bs12-explicit-matrix-below-the-twisted-laplacian.md
- e4cd2b4dbc5542ee67f4a781f6b4825a3a49f4b1fb710a3742f00f5fc15a3fb3  bs12-explicit-matrix-below-the-twisted-laplacian-proof.md
- 6fcf82c29a85c85957cc97c70b14a7dfd60796125ba8aa5cb5a2adac2135fefc  frobenius-stability-is-a-ground-state-trace-bound.md (statement, taken as given)
- 2c2e86cd340ae2850e7c521a530d5ec2b43797779e2c3142766935b7e6133fa5  bs12-has-no-fd-h2-but-is-not-frobenius-stable-proof.md (only the bounds on w in part 2, recomputed)
- 7da6bf0a93c0ef09e226093405583cbaa3f03ddad04ddc277bf9713bc87babb0  cert.py

## What I checked, line by line

**Step 0.** With z = sum_x e_x (x) W e_x and phi^c(s)^* = phi(s)^t: (phi(s)^t (x) 1) z = sum_y e_y (x) W phi(s) e_y. So the s-th term of <Delta z, z> is
||W phi(s) - Psi(s) W||^2; the conjugate is in the right place. <(M^t (x) 1) z, z> = sum_(x,y) M_xy <W e_x, W e_y> = sum M_xy (W^*W)_yx = tr(M W^*W), with
products linear in the first entry. So the transpose is needed and right (the k_i are not real). Every vector of C^k (x) H is such a z, W need not be an
isometry, and H may be infinite-dimensional. So (1) for all Psi and W is exactly M^t (x) 1 <= Delta. tr M^t = tr M. The cited claim is used as stated
(definition of E, and item 2: failure of (b) gives failure of (a)).

**Identity (2).** S A W = S X + Y a + W T a; A^2 S W = A^2 Y + A X T + X a T + W a^2 T. The difference is (2). Correct.

**l and q.** T f = cos f + sin e_(m-1); T^*w is computed from u^* e_0 = cos e_0 + sin f. The five terms of (2) at f, paired with W w, give:
X f with cos(1 + a^*) w - T^*w = k1; X e_(m-1) with sin (conj(c_(m-1)) + a^*) w = k2; Y f with (a^(*2) - 1) w = k3; and the four quadratic terms of q with the
signs in the text. The three substitution rules for A^*W, A^(*2)W, S^*W are right. Also confirmed numerically for random W (relative error below 4e-13).

**Step 2.** ||w||^2 <= 4/3, ||w|| <= 1.1548. |q| <= ||w||(||X||^2 + 3||X|| ||Y||) <= 1.16 * 2.5 e = 2.9 e (the sharp factor is 2.08, not 2.5). |l| uses that f and
e_(m-1) are orthonormal. 3L <= 3/132 (m >= 2). Completion of the square and the final rearrangement are right.

**Step 3.** The coefficients of (t^* - 1 - a^*) w and (a^(*2) - 1) w recomputed for m >= 2, including j = 0 and j = m-1: bounds as quoted. The formula for k1 in terms of
these is right, signs included. The extra term: the f-part is orthogonal to the rest, so its norm is at most (h^2 + (3.32 h^2/2)^2)^(1/2) <= 1.09 h <= 1.3 h.
8.2832 + 1.3/2^(1/2) = 9.21 <= 9.3. ||k2|| <= 2.31 h. Sum: 86.49 + 5.76/m + 157.92 <= 247.3 m <= 250 m. sin(1/4)/(1/4) = 0.9896. |1 - c_0| >= 4 * 2^(-m) by concavity of the
sine. 3.92/66 - 125/4356 = 0.05939 - 0.02870 = 0.03070 >= 0.03. Correct.

**Step 4.** T a - a^2 T = t(ua - au), two nonzero entries of modulus sin(h)|1 - c_0|. 2 (2 pi)^2 (4/3)^2 = 140.4 <= 141. 0.03/141 = 2.1e-4 >= 2e-4. Correct.

## The numerical tests

*cert.py* tests the right thing: its matrix is the form of (1) for M (not for M^t, which is right for (1)), with the right phi, k1, k2, k3 and lambda = L, and a
Cholesky test with a tolerance 1e-11 that is far below the size of M. I ran it: positive for m = 2, 3, 4, 5. Its limits: it uses only the orbits of 1/(2^n - 1) and few phases, so
no orbit such as that of 1/5 or 1/9; it does not say how much room is left; and it prints the bound with 0.029, the text has 0.03 (the trace found is above both).
It is a test, not a proof; the proof does not depend on it.

*My own test* (`t1.py` in my folder, plain Python): all doubling orbits of p/N of length at most 6 for N = 1, 3, 5, 7, 9, 15, 31 (m = 2, 3) and N = 1, 3, 7, 15 (m = 4), with
phases, 96 representations. It checks (2) with l + q for random W, and finds the largest s with s M^t (x) 1 <= Delta. No failure; the smallest critical s is 14.2 (m = 2), 16.5 (m = 3), 16.7 (m = 4),
each time in the representation V_m itself. tr M * 4^m m = 0.095 to 0.0995, def^2 * 16^m = 88 to 96, and the three norms are below the bounds. So the inequality has a
factor of at least 14 to spare there.

## Corrections (none touches the result)

1. *Missing dependency.* Step 3 quotes two bounds from the proof of `bs12-has-no-fd-h2-but-is-not-frobenius-stable`. That claim is not in `requires`. Either add it, or
   (better, three lines) copy the coefficients of (t^* - 1 - a^*) w and k3, so that the page does not lean on the inside of another proof.
2. Say why the last part of ||k1|| is at most 1.3 h: orthogonality of f. With the plain triangle inequality one gets 1.42 h at m = 2; the total 9.3 still holds.
3. The letter S is the generating set in step 0 and the image of t in step 1; phi_m(t) = t u uses t for the generator and for the matrix. Say so once, or rename.
4. In the statement, "h" is an angle and M depends on m; writing M_m would make clear that there is one matrix for each m.
5. "To undo it one has to change all m steps" is a picture. It is not proved here; mark it as such or keep it inside "The picture" with "roughly".

## Weakest point

The borrowed bounds in step 3 (correction 1). I recomputed them; they hold. The mathematics has no gap that I could find.
