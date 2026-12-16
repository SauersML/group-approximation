---
rg: 2
id: polygon-reflections-newton-step-proof
kind: route
title: Bend along the mirrors and solve the linearised closing condition with a contracting semigroup
target: polygon-reflections-newton-step
requires: []
---
C denotes constants depending only on n and J, which may change from line to line; the constant of the claim is chosen last. ||.||_* stands for either of the norms ||.|| and ||.||_2 in statements that hold for both.

**1. Two almost commuting reflections.** *Let s, t be reflections with ||[s,t]|| <= 1/2. There is a unitary Z such that Z t Z^* commutes with s and ||Z - 1||_* <= C ||[s,t]||_*.* Proof. Let y = (t + sts)/2. It commutes with s, it is self-adjoint, and y - t = s[t,s]/2. So ||y - t|| <= 1/4 and ||y^2 - 1||_* = ||y^2 - t^2||_* <= C ||[s,t]||_*, and y is invertible. Let t' = y|y|^-1, a reflection commuting with s. As ||y|| <= 1, ||t' - y||_* = || |y| - 1 ||_* <= ||y^2 - 1||_*, so ||t' - t||_* <= C ||[s,t]||_*. In the operator norm, ||t'-t|| <= ||t' - y|| + ||y-t|| <= (1 - 3/4) + 1/4 < 1. Let Z_0 = (1 + t't)/2. Then Z_0 t = (t + t')/2 = t' Z_0, ||Z_0 - 1||_* = ||t't - 1||_*/2 = ||t'-t||_*/2, and Z_0 is invertible. Z_0^*Z_0 = (2 + tt' + t't)/4 commutes with t. So the unitary Z = Z_0 |Z_0|^-1 satisfies Z t = t' Z, and ||Z - 1||_* <= C ||t'-t||_*.

**2. Making the chain exact.** *Let S be an n-tuple of reflections with def(S) <= 1/C. There is S^c with ||S^c_j - S_j||_* <= C max_i ||[S_i,S_{i+1}]||_*, with [S^c_i,S^c_{i+1}] = 0 for i = 1,...,n-1 and ||[S^c_n,S^c_1]||_* <= C max_i ||[S_i,S_{i+1}]||_*.* Proof. For i = 1,...,n-1 in turn apply step 1 to s = S_i, t = S_{i+1} (the current values), and conjugate all S_j with j > i by the Z obtained. This makes [S_i,S_{i+1}] = 0, does not change [S_j,S_{j+1}] for j < i, conjugates it for i < j < n, and changes [S_n,S_1] by at most C ||Z-1||_*. We say that S^c is *chain exact*.

**3. The semigroup.** Let S be a tuple of reflections. For x in M_d let E_i x = (x + S_i x S_i)/2. This is the orthogonal projection of (M_d, ||.||_2) onto the commutant of S_i. Let L = E_1 + ... + E_n. Then

(3.1) <L x, x> = sum_i ||E_i x||_2^2 = (1/4) sum_i ||S_i x + x S_i||_2^2.

Moreover e^{-tE_i} x = x - (1 - e^{-t}) E_i x = ((1+e^{-t})/2) x - ((1-e^{-t})/2) S_i x S_i, so ||e^{-tE_i} x||_* <= ||x||_* for t >= 0. By the Trotter product formula ||e^{-tL}x||_* <= ||x||_*. Also e^{-tL} preserves self-adjointness.

**4. One step.** Let S be chain exact with double gap k/2, and let h' = ||[S_n,S_1]|| <= C h (with some constant of the type considered), D = ||[S_n,S_1]||_2. By step 1 there is a unitary Z such that Z S_n Z^* commutes with S_1, ||Z-1|| <= C h' and ||Z-1||_2 <= C D. Let z = -i log Z, a self-adjoint matrix with ||z|| <= C h' and ||z||_2 <= C D. Let t_0 = C_1 k^-2 log(1/h), y_t = e^{-tL} z and

x_i = E_i ( int_0^{t_0} y_t dt ), i = 1,...,n.

Then x_i is self-adjoint and commutes with S_i, and sum_i x_i = int_0^{t_0} L y_t dt = z - y_{t_0}. By (3.1), <Lx,x> >= (k^2/16) ||x||_2^2. So for suitable C_1, ||y_{t_0}||_2 <= h ||z||_2, and

||x_i|| <= t_0 ||z|| <= C k^-2 h log(1/h), ||x_i||_2 <= C k^-2 ||z||_2.

Put X_i = exp(i x_i), Y_j = X_1 X_2 ... X_{j-1} (Y_1 = 1), and S'_j = Y_j S_j Y_j^*. For j <= n-1, as X_j commutes with S_j,

[S'_j,S'_{j+1}] = Y_{j+1} [S_j,S_{j+1}] Y_{j+1}^* = 0.

So S' is chain exact. Also S'_1 = S_1, and S'_n = Y S_n Y^* with Y = X_1 X_2...X_n, because X_n commutes with S_n. Expanding the exponentials (all exponents have norm at most 1),

||Y - Z||_2 <= || sum_i x_i - z ||_2 + C (max_i ||x_i|| + ||z||)(max_i ||x_i||_2 + ||z||_2) <= ( h + C k^-4 h log(1/h) ) C D,

||Y - Z|| <= ||y_{t_0}|| + C (max_i ||x_i|| + ||z||)^2 <= C h' + C k^-4 h^2 log(1/h)^2 <= C h.

As Z S_n Z^* commutes with S_1, ||[S'_n,S'_1]||_* <= 4 ||Y - Z||_*. With the hypothesis on h we get

(4.1) ||[S'_n,S'_1]||_2 <= h^(1/2) D/2 and ||[S'_n,S'_1]|| <= C h.

The change is ||S'_j - S_j|| <= 2 sum_i ||X_i - 1|| <= C k^-2 h log(1/h).

**5. J steps.** Start with S as in the claim and make it chain exact by step 2; this costs C h in operator norm. Then apply step 4 J times. The constants C grow in each step, but there are only J steps. The total change in operator norm is at most C k^-2 h log(1/h) <= h^(1/2), and this is at most k/C' for any prescribed C', by the hypothesis on h. A change of each S_j by at most a in operator norm changes ||[S_j,x]||_2 by at most 2a ||x - tr x||_2 and ||S_jx + xS_j||_2 by at most 2a||x||_2. So the double gap stays at least k/2 all the time. By (4.1) the final value of def_2 is at most h^(J/2) 2^-J C h <= h^(J/2). QED
