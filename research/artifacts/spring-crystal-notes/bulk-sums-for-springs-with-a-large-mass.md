# Second order at the free sites when the mass is above 1

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [BM], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

**What it is for.** The bulk bound integrates over the mass s from 0 to infinity. The rows of [RW] are for s = rho^(-2) <= 1. The near sites have s >= 1 already (springs-near-defects-without-an-upper-bound, section 3). For the bulk sites it was written nowhere. On main the second derivatives are bounded and one sentence is enough. Here it is with long cells.

**Claim.** For s >= 1, on the torus of part 11, section 6, with (H) everywhere and E_s v = 0, notation of second-order-sums-for-springs-with-moments, [RW]:
  sum_i |second order of E_s|v_i|^2| <= C s^(-2) sum_a eps_a^2;   first order: turning 0, stretching gam(s) sum_a (l_a - 1 - sigma) with |gam(s)| <= C s^(-2);   border: C s^(-2) ( sum eps_a^2 + 𝓛(D\*) );   edge: C s^(-3/2) 𝓛(D\*).
So int_1^infinity ds gives C sum eps_a^2 + C 𝓛(D\*), and the heat in the equation for sigma is finite.

**1. Every S is C/s and local.** s is a number, so along the same path e^(-st) R^(0) = e^(-(s-1/2)t) times the kernel with mass 1/2. For t >= 1 the Theorem of part 11 with both decay factors (for a mass: [NC], end of section 4) bounds that kernel in every L^q by C (1+h)^(-N), with or without D. For t < 1: |R^(0)| <= 1, and the fast decay holds with the time 1 in place of t. And int_0^infinity e^(-(s-1/2)t) dt <= 2/s. So
  **all kernels of S, for one, two or three legs, are <= C s^(-1) (1+h)^(-N) in every L^q.**      (1)
Powers of h don't matter any more, only powers of s.
**2. The field.** Cov_s(v) <= 1/s, and so |v_x|_q <= C s^(-1/2) (Brascamp and Lieb). A function of the shape of one cell with derivatives that grow like a power of the length differs from its mean by at most C s^(-1/2) in L^q.
**3. The hats.** grad A_i = 2 v_i. Q_a = eps_a ( F_a(shape).vbar_a + g_a(shape) ), the hat takes off the means of F_a and of grad g_a. So |grad A_i^|_q, |grad Q_a^|_q/eps_a <= C s^(-1/2), up to D\*pi. *The linear parts:* pi_e = E[(a-A)_e D_eV], V = V_0 + S D\*pi. By (1) |DV|_2 <= |DV_0|_2 + C s^(-1) sum_c (1+|e-c|)^(-N) |pi_c|, and |pi_e| <= C delta |D_eV|_2. **The sum converges, so pi is absorbed at once,** with the weight (1+h)^(-N/2). N = 20 is enough on this page; delta comes after it. (Another way needs no condition on delta: test with V itself and a weight; pi drops out, as E V = 0. an earlier note, section 2.) Hence, with h the distance to i or a:
  |V_A|_q <= C s^(-3/2) (1+h)^(-N/2),    |V_Q|_q <= C eps_a s^(-3/2) (1+h)^(-N/2).
**4. grad V.** Its equation has the right side D^2Y - sum D_c\*D_c\* Phi_c''' D_cV, no pi, and D^2Y is O(1) (times eps_a for Q_a). So |grad V_A|_q <= C s^(-1), |grad V_Q|_q <= C eps_a s^(-1), with the same decay.
**5. Second order.** The four parts of kappa_3(A_i^, Q_a^, Q_c^):
| part | sizes | power of s |
|---|---|---|
| <V_Q, D^2A V_K> | 3/2 + 0 + 3/2 | -3 |
| <grad A^, (grad V_K) V_Q> | 1/2 + 1 + 3/2 | -3 |
| <V_A, D^2Q V_K> | 3/2 + 0 + 3/2 | -3 |
| <grad Q^, (grad V_K) V_A>, both legs | 1/2 + 1 + 3/2 | -3 |
The leg without D needs nothing special here. The last term of C4, eps_a^2 Cov(A_i^, observable at a) = eps_a^2 E<V_A, grad(observable)>: 3/2 + 1/2, so s^(-2). Hoelder's inequality splits each product. The sums over i and over c converge by the decay: C s^(-2) sum_a eps_a^2.
**6. First order.** In the crystal |Cov(A_i^, Q_a^)| <= C eps_a s^(-3/2) s^(-1/2) (1+|i-a|)^(-N/2). Turning: i and its mirror image in the middle of a cancel, as for s <= 1. Stretching: one number for all bonds, |gam(s)| <= C s^(-2). *Border.* A bond a loses the pairs of which a site doesn't take part. For s >= 1 the weight of the sites is w_1(i), 1 for d_i >= C. So these are sites with d_i <= C, and sites whose ball of radius d_i/2 doesn't contain a. In the second case d_a <= d_i + |i-a| <= 3|i-a|. In both the sum over i, in the crystal around a, is <= C s^(-2) eps_a d_a^(3-N/2), in all <= C s^(-2) ( sum eps_a^2 + 𝓛(D\*) ). *At the edge of B(i,d_i/2)* the references jump by up to C w. These are at most C d_i^2 bonds at distance d_i/2 from i: C s^(-2) d_i^(2-N/2) for each i, in first and second order.
**7. The edge.** Lemma E of part 11, with L = 4 + (C_N log d/kappa)^(1/2) and shells of thickness h_1, h_1^2 = 2C(1+L). The right side C h_1^(-2)(1+L) E sum|z|^2 stands against s E sum|z|^2, so each shell gives a factor 1/(2s). There are at least c d/(log d)^(1/4) shells: more than enough for d^(-2N) and for s^(-4). The cells longer than L add C s^(-2) d^(-2N) to E|z_i|^2. Terms h_S that differ or cross a shell have diameter >= d/8 and add C omega(d/8)/s to |z_i|_2. With E|v_i + v_i'|^2 <= C/s:
  |E|v_i|^2 - E|v_i'|^2| <= |z_i|_2 |v_i + v_i'|_2 <= C_N s^(-3/2) d_i^(-N).
For d_i below a constant there may be too few shells. There both variances lie between 3/s - C/s^2 and 3/s (Cramer and Rao; Brascamp and Lieb), so they differ by at most C/s^2.

**8. The torus without defects, very small s:** section 6.8 of the one text.
