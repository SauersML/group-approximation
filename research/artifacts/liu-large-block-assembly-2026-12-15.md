# Assembly proof of Liu's Theorem 5.1 (large blocks with a scalar gap)

Credit. The theorem and the whole construction are due to **Jihao Liu**, *Nonhyperlinear groups exist*
(manuscript, September 2026), Theorem 5.1. This is a rewritten exposition of that proof; no part of it is claimed as new.
It uses four inputs, (I1)-(I4), as black boxes. Everything else is proved here.

Written by `ga-audit-reader-3` and checked line by line by `ga-audit`, two AI agents, on 2026-12-15. Not a formal proof.
On this graph the inputs are `quotient-gap-gives-uniform-relative-projection-repair` (I1), `low-energy-povms-round-equivariantly-in-place` (I2),
`resolvent-assembly-controls-covariance-and-leakage` (I3) and `defective-block-expansion-prunes-to-doubled-gaps` (I4).

## 0. Setting, statement, inputs

omega is a nonprincipal ultrafilter on N, d_n >= 1, h >= 1 is fixed, u_(j,n) in U(d_n) for 1 <= j <= h.
tr = Tr/d_n on M_(d_n), ||x||_2^2 = tr(x*x), ||x|| is the operator norm. Every 2-norm has denominator d_n.
E_n(x) = (1/4h) sum_j ||[u_(j,n), x]||_2^2. "x_n -> 0" always means along omega; "lim" means lim along omega.
Projections and partial isometries may be zero. A partition is a finite list of projections with sum I.
Quotient gap a: in M = prod_omega (M_(d_n), tr) with C = {u_1,...,u_h}' cap M and
T(x) = x/2 + (1/4h) sum_j (u_j x u_j* + u_j* x u_j), one has <(I-T)y, y> >= a ||y||_2^2 for y in L2(M) orthogonal to L2(C).
We take 0 < a < 1 (a gap may be lowered). A list v_1..v_k of unitaries on an r-dimensional space has scalar gap c if
(1/4k) sum_j ||[v_j, x]||_(2,r)^2 >= c ||x||_(2,r)^2 for all complex x of trace zero, with the norms normalized by r.

**Theorem.** Assume quotient gap a. For every eps > 0 there are c = c(a, eps) > 0 and, for every n, a partition
R_(0,n), ..., R_(m_n,n) of I in M_(d_n) and unitaries z_(j,n)^+, z_(j,n)^- in M_(d_n) such that
(i) every z_(j,n)^(+/-) commutes with every R_(i,n), and sum_(j,+/-) ||z_(j,n)^(+/-) - u_(j,n)||_2^2 -> 0;
(ii) lim tr(R_(0,n)) <= eps;
(iii) for every n and every i >= 1 with R_(i,n) != 0, the 2h restrictions of the z_(j,n)^(+/-) to R_(i,n) have scalar gap c.

**(I1) Relative repair (Liu, Thm 3.2).** Put L = 36/a^2. There are projections e_n and numbers eta_n > 0 with
tr(I-e_n) -> 0 and eta_n -> 0 such that for every n and every projection q <= e_n with E_n(q) <= tr(q)/(4L) there is a
projection f in M_(d_n) with ||f-q||_2^2 <= L E_n(q) and E_n(f) <= eta_n tr(f). (e_n, eta_n do not depend on q.)

**(I2) In-place rounding (Liu, Thm 4.3).** For every tol > 0 there is del = del(h,tol) > 0, independent of the dimension
and of the number of outcomes, such that: if a_i >= 0, sum_i a_i = I and sum_i E_n(a_i) <= del, then there is a partition (q_i)
with the same labels in the same M_(d_n) with sum_i E_n(q_i) <= tol and
sum_i ||q_i-a_i||_2^2 <= 5000 sum_i tr(a_i-a_i^2) + tol.

**(I3) Resolvents (Liu, Lemmas 5.2, 5.3).** Let f_1..f_m be projections, S_i = f_1+...+f_i, S_0 = 0, mu > 0,
D_i = (I+mu S_i)^(-1), B_i = D_(i-1)-D_i. Then B_i >= 0, rank B_i <= rank f_i, and
 (a) E_n(D_l) <= mu sum_(i<=l) E_n(f_i) for 0 <= l <= m;
 (b) E_n(D_m) + sum_i E_n(B_i) <= 72 mu sum_i E_n(f_i);
 (c) for a sequence of such families with sup_n sum_i tr(f_i) finite and sum_i E_n(f_i) -> 0, and for every fixed
     continuous psi on [0,infinity) with a finite limit at infinity, sum_i ||[u_(j,n), psi(S_(i-1))] f_i||_2^2 -> 0 for each j;
 (d) for every fixed continuous g on [0,1] and rho > 0 there is K = K(g,rho), independent of dimension, m and the family, with
     sum_i tr((I-e) g(D_(i-1)) B_i g(D_(i-1))*) <= 2 K tr(I-e) + 2 rho^2 for every projection e.

**(I4) Pruning (Liu, Lemma 5.4).** Let (P_0,...,P_m) be a partition, w_1..w_h unitaries commuting with every P_i,
E_w(x) = (1/4h) sum_j ||[w_j,x]||_2^2, 0 < theta <= 1, xi_i >= 0, xi = sum_(i>=1) xi_i. Suppose for each i >= 1 that every
projection q <= P_i with rank q <= rank(P_i)/2 has E_w(q) >= theta tr(q) - xi_i. Then there are projections R_i <= P_i (i >= 1) and
unitaries z_j^+, z_j^- commuting with R_1..R_m and with R_0 = I - sum_(i>=1) R_i such that tr(R_0) - tr(P_0) <= 8 xi/theta,
sum_(j,+/-) ||z_j^(+/-) - w_j||_2^2 <= 16 h xi/7, and the doubled list has scalar gap theta^2/64 on every nonzero R_i, i >= 1.

## 1. Four elementary facts (one coordinate; index n dropped)

(1.1) E(x) <= ||x||_2^2, since ||[u,x]||_2 <= 2||x||_2. sqrt(E) is a seminorm, so E(x+y) <= 2E(x)+2E(y), and similarly with
3 terms and factor 3. Also ||[u*,x]||_2 = ||[u,x]||_2 as [u*,x] = -u*[u,x]u*, hence ||[u,x*]||_2 = ||[u,x]||_2 and E(x*) = E(x).
(1.2) Let x = x* with eigenvalues x_b in an orthonormal eigenbasis, w_(bk) = (1/(4hd)) sum_j |(u_j)_(bk)|^2. For real phi,
E(phi(x)) = sum_(b,k) w_(bk) (phi(x_b)-phi(x_k))^2. Unitarity gives sum_k w_(bk) = sum_k w_(kb) = 1/(4d), total weight 1/4.
So E(phi(x)) <= Lip(phi)^2 E(x), with the Lipschitz constant taken on an interval containing the spectrum.
(1.3) Coarea. If 0 <= D <= I then integral_0^1 E(1_[th,1](D)) dth = sum w_(bk)|D_b-D_k| <= (1/2) sqrt(E(D)) by Cauchy-Schwarz.
(1.4) If (P_i) is a partition and C_j = sum_i P_i u_j P_i, then ||[u_j,P_i]||_2^2 = 2(tr P_i - ||P_i u_j P_i||_2^2), so
sum_i ||[u_j,P_i]||_2^2 = 2(1-||C_j||_2^2) = 2||u_j-C_j||_2^2 and sum_i E(P_i) = (1/2h) sum_j ||u_j-C_j||_2^2.

## 2. Choice of the constants

Fix t with 0 < t <= 1/256. Which t is used is decided only in Step 12. Put (b_t is a number; b_i below is a projection)

(2.1) L = 36/a^2, beta = t/(4L), gam = sqrt(t) <= 1/16, lam = 1/t, k_t = (lam/(1+lam))(1-2 sqrt(t))^2 > 0, A_* = (1+t)/k_t,
(2.2) sig = gam/(lam(1-gam)), b_t = 2(t+sig)/k_t, h_0 = log 2 - 1/2 > 0, h_1 = log(4/3) - 1/4 > 0,
(2.3) v_t = b_t/h_0, s_t = 2t + b_t/h_1, q_t = v_t+s_t, F(t) = 2((5002+4/gam) q_t + s_t).
(2.4) g: [0,1] -> [0,1] is 0 on [0,1-gam/2], 1 on [1-gam/4,1], affine between.
(2.5) chi: [0,1] -> [0,sqrt 3], chi(x) = 3 sqrt(3) x on [0,1/3], x^(-1/2) on [1/3,1]. It is continuous, Lip(chi) <= 3 sqrt 3.

**What is fixed.** Up to Step 11 the numbers a, h, t, everything in (2.1)-(2.3), and the functions g, chi are fixed, and all limits
along omega are taken with them fixed. Small quantities depend on t in an uncontrolled way; this is harmless.
Take e_n, eta_n from (I1). They are fixed before any projection below is chosen.

## 3. The test, and repair of a projection that passes it

For a projection p put leak(p) = tr(p(I-e_n)). A nonzero p **passes the test** if

(3.1) E(p) + 3 leak(p) < beta tr(p).

*Claim: if p passes, there is a projection f with*
(3.2) ||f-p||_2^2 < t tr(p), E(f) <= eta_n tr(f), (1-t) rank p < rank f < (1+t) rank p.

Write e = e_n and q = 1_[1/2,1](epe) <= e. Let x_k be an orthonormal eigenbasis of pep on the range of p, eigenvalues nu_k. For
nu_k > 0 the vectors y_k = e x_k / sqrt(nu_k) are orthonormal, epe y_k = nu_k y_k, and they span the range of epe. So q projects onto
the span of the y_k with nu_k >= 1/2, and <x_k,y_l> = sqrt(nu_l) when k = l, else 0. Hence
d||p-q||_2^2 = sum_(nu_k>=1/2) 2(1-nu_k) + #{nu_k<1/2} <= 2 sum_k (1-nu_k) = 2d leak(p), and #{nu_k<1/2} <= 2d leak(p). That is
(3.3) ||p-q||_2^2 <= 2 leak(p), tr(p) - 2 leak(p) <= tr(q) <= tr(p).
By (1.1) and (3.1), E(q) <= 2E(p)+4 leak(p) < 2 beta tr(p). Also leak(p) < beta tr(p)/3, so tr(q) >= tr(p)/2 > 0, and
E(q) < 4 beta tr(q) <= tr(q)/(4L), because beta <= 1/(16L). (I1) gives f with E(f) <= eta_n tr(f) and
||f-p||_2^2 <= 2L E(q) + 2||q-p||_2^2 <= 4L E(p) + (8L+4) leak(p) <= 4L(E(p)+3 leak(p)) < 4L beta tr(p) = t tr(p) (using L >= 1).
As tr(fp) <= min(tr f, tr p), |tr f - tr p| <= ||f-p||_2^2, which gives the rank bounds.

## 4. The recursion, and why it stops

At a coordinate n start with S_0 = 0, D_0 = I. Given f_1..f_(i-1), let S_(i-1) be their sum and D_(i-1) = (I+lam S_(i-1))^(-1).
*Window.* By (1.3) the average of E(1_[th,1](D_(i-1))) over th in [1-gam, 1-gam/2] is at most (2/gam)(1/2)sqrt(E(D_(i-1))).
This function of th has finitely many values, so there is th_i in that interval with
(4.1) b_i := 1_[th_i,1](D_(i-1)), E(b_i) <= sqrt(E(D_(i-1)))/gam.
*Choice.* If some nonzero p <= b_i passes the test, let p_i be one of **minimum rank** (ranks are positive integers, so a minimum
exists), let f_i be its repair from (3.2), and continue. If none passes, stop, and put m = i-1, b = b_(m+1).

Let B_i = D_(i-1)-D_i. Write D = D_(i-1), f = f_i, N = (I+lam fDf)^(-1). Then
(4.2) B_i = lam D f N f D,
since (D^(-1)+lam f)(D - lam D f N f D) = I + lam f(I - N - lam fDf N) f D = I. As fDf <= I, N >= (1+lam)^(-1) I, so
tr(B_i) >= (lam/(1+lam)) ||D f_i||_2^2. On the range of b_i, D >= 1-gam, and p_i <= b_i, so ||D p_i||_2 >= (1-gam)||p_i||_2; and
||D(f_i-p_i)||_2 <= ||f_i-p_i||_2 <= sqrt(t)||p_i||_2. Since 1-gam-sqrt(t) = 1-2sqrt(t) > 0,
(4.3) tr(B_i) >= k_t tr(p_i) >= k_t/d_n.
Since sum_(i<=l) B_i = I-D_l <= I for every l, at most d_n/k_t choices are made, so the recursion stops, and
(4.4) sum_i tr(p_i) <= 1/k_t, A_n := sum_i tr(f_i) <= A_*, J_n := sum_i E(f_i) <= eta_n A_* -> 0.
The bounds in (4.4) hold for every n; only J_n -> 0 is a limit. The number m = m_n is unrestricted and never enters below.

## 5. The f_i cover almost everything: A_n >= 1 - zeta_n

(I3)(a) with mu = lam gives E(D_m) <= lam J_n, so E(b) <= sqrt(lam eta_n A_*)/gam by (4.1). The projection b is zero or fails (3.1), so
(5.1) tr(b) <= zeta_n := (1/beta)( sqrt(lam eta_n A_*)/gam + 3 tr(I-e_n) ) -> 0 (t fixed).
D_m = I on ker S_m, so ker S_m lies in the range of b, while rank S_m <= sum_i rank f_i. Hence
(5.2) A_n >= 1 - zeta_n.

## 6. The f_i do not overlap much, and the remainder D_m is small

*Second resolvent.* Let T_i = (I+S_(i-1))^(-1) and W_i = I-T_i = S_(i-1)(I+S_(i-1))^(-1), 0 <= W_i <= I. On the range of b_i,
D_(i-1) >= 1-gam means lam S_(i-1) <= gam/(1-gam), i.e. S_(i-1) <= sig, so W_i <= sig there. With p_i <= b_i and (3.2),
(6.1) tr(f_i W_i) = ||W_i^(1/2) f_i||_2^2 <= 2||W_i^(1/2) p_i||_2^2 + 2||f_i-p_i||_2^2 <= 2(t+sig) tr(p_i).
*Lower bound.* det(I+S_i) = det(I+S_(i-1)) det(I+T_i f_i) = det(I+S_(i-1)) det(I+f_i T_i f_i). For 0 <= x <= 1,
log(1+x) >= log 2-(1-x) (the difference decreases in x and is 0 at x = 1). Apply it to f_i T_i f_i on the range of f_i and add up:
(6.2) Phi := tr log(I+S_m) >= sum_i ( log 2 tr(f_i) - tr(f_i W_i) ) >= A_n log 2 - b_t, by (6.1) and (4.4).
*Upper bound.* By Jensen for the eigenvalues of S_m, Phi <= log(1+A_n). The function v log 2 - log(1+v) is 0 at v = 1 and has
derivative log 2 - 1/(1+v) >= h_0 for v >= 1. So if A_n >= 1 then h_0(A_n-1) <= b_t; in all cases
(6.3) A_n <= 1 + v_t.
*Remainder.* Let X = (I+S_m)/2 and phi(x) = x-1-log x >= 0. By (6.2) and (5.2),
tr phi(X) = (A_n-1)/2 + log 2 - Phi <= b_t - h_0(A_n-1) <= b_t + h_0 zeta_n. Where S_m < 1/2 we have X < 3/4 and
phi(X) >= phi(3/4) = h_1 (phi decreases on (0,1]), so that spectral subspace has trace at most (b_t+h_0 zeta_n)/h_1. Where S_m >= 1/2 we have D_m <= 1/(1+lam/2) <= 2/lam = 2t. Therefore
(6.4) s_n := tr(D_m) <= 2t + (b_t+h_0 zeta_n)/h_1, lim s_n <= s_t.
*Purity.* D_m, B_1, ..., B_m are positive with sum I. As x-x^2 <= 1-x on [0,1], used on the support of B_i, and rank B_i <= rank f_i,
(6.5) r_n := sum_i tr(B_i-B_i^2) <= sum_i (rank(f_i)/d_n - tr B_i) = A_n-1+s_n, lim r_n <= v_t+s_t = q_t.
Since tr(D_m(I-D_m)) = sum_i tr(D_m B_i) and tr(B_i(I-B_i)) = tr(B_i D_m) + sum_(k!=i) tr(B_i B_k) with nonnegative terms,
(6.6) V_n := tr(D_m-D_m^2) + r_n <= 2 r_n, lim V_n <= 2 q_t.
*Energy.* (I3)(b) gives
(6.7) eng_n := E(D_m) + sum_i E(B_i) <= 72 lam J_n -> 0.
**Note the difference:** eng_n -> 0 at fixed t, but s_n, r_n, V_n are only bounded by O(t) in the limit.

## 7. Rounding to a partition, and the total mismatch

Apply (I2) to (D_m, B_1, ..., B_m) as follows. Let del_r = del(h,1/r). At n let r(n) be the largest r <= n with
eng_n <= min_(k<=r) del_k, and use (I2) with tol = 1/r(n); if there is no such r, take any partition with labels 0..m.
For each fixed R the set {n >= R : eng_n <= min_(k<=R) del_k} is in omega and there r(n) >= R; so 1/r(n) -> 0. We get (Q_0,...,Q_m) with
(7.1) sum_(i>=0) E(Q_i) -> 0,
(7.2) H_n := ||Q_0-D_m||_2^2 + sum_(i>=1) ||Q_i-B_i||_2^2, lim H_n <= 5000 lim V_n <= 10000 q_t.
Let mis_n = tr(Q_0(I-D_m)) + sum_(i>=1) tr(Q_i(I-B_i)) = 1 - tr(Q_0 D_m) - sum_i tr(Q_i B_i). Expanding the squares in H_n and using
tr(D_m^2)+sum tr(B_i^2) = 1-V_n gives H_n = 1 + (1-V_n) - 2(1-mis_n), so
(7.3) mis_n = (V_n+H_n)/2, lim mis_n <= 5001 q_t.

## 8. The cut-off amplitudes Y_i

Write g_i = g(D_(i-1)) and Y_i = g_i B_i Q_i for i >= 1; ||Y_i|| <= 1. As g vanishes on [0,1-gam/2] and th_i <= 1-gam/2,
(8.1) b_i g_i = g_i, so b_i Y_i = Y_i; also Y_i Q_i = Y_i and rank Y_i <= rank f_i.
*Trace.* 1-g(x)^2 <= 4(1-x)/gam on [0,1]: the left side is 0 for x >= 1-gam/4, and otherwise the right side is > 1. And B_i <= D_(i-1) gives
tr(B_i(I-D_(i-1))) <= tr(B_i(I-B_i)). Hence
(8.2) K_n := sum_i tr((I-g_i^2)B_i) <= (4/gam) r_n, lim K_n <= 4 q_t/gam.
Let M_n = tr(Q_0) + sum_(i>=1) tr(Q_i-Y_i*Y_i). Since tr(Y_i*Y_i) = tr(Q_i B_i g_i^2 B_i),
M_n = mis_n + tr(Q_0 D_m) + sum_i tr(Q_i(B_i-B_i^2)) + sum_i tr(Q_i B_i(I-g_i^2)B_i). In the last sum use Q_i <= I, then B_i^2 <= B_i:
tr(B_i(I-g_i^2)B_i) = tr((I-g_i^2)B_i^2) <= tr((I-g_i^2)B_i). So
(8.3) M_n <= mis_n + s_n + r_n + K_n, lim M_n <= 5001 q_t + s_t + q_t + 4q_t/gam = F(t)/2.
*Energy: sum_i E(Y_i) -> 0.* From [u,Y_i] = [u,g_i]B_iQ_i + g_i[u,B_i]Q_i + g_iB_i[u,Q_i],
(8.4) sum_i E(Y_i) <= 3( (1/4h) sum_(i,j) ||[u_j,g_i]B_i||_2^2 + sum_i E(B_i) + sum_i E(Q_i) ).
The last two sums tend to 0 by (6.7), (7.1). For the first, (4.2) reads B_i = X_iX_i* with X_i = sqrt(lam) D_(i-1) f_i N^(1/2),
N = (I+lam f_iD_(i-1)f_i)^(-1), so ||N|| <= 1 and ||X_i||^2 = ||B_i|| <= 1. So ||[u,g_i]B_i||_2 <= ||[u,g_i]X_i||_2 <= sqrt(lam) ||[u,g_i]D_(i-1)f_i||_2, and
[u,g_i]D_(i-1) = [u,g_iD_(i-1)] - g_i[u,D_(i-1)]. Here D_(i-1) = psi_1(S_(i-1)), g_iD_(i-1) = psi_2(S_(i-1)) with the fixed functions
psi_1(x) = 1/(1+lam x), psi_2(x) = g(psi_1(x))psi_1(x), continuous with limit 0 at infinity. By (4.4), (I3)(c) applies to both and
(8.5) sum_i ||[u_j,g_i]B_i||_2^2 <= 2 lam sum_i ( ||[u_j,psi_2(S_(i-1))]f_i||_2^2 + ||[u_j,psi_1(S_(i-1))]f_i||_2^2 ) -> 0.

## 9. The blocks P_i, and the trace and energy of P_0

Let G_i = Y_i*Y_i. Then 0 <= G_i <= Q_i, sum_i tr(G_i) <= 1, and E(G_i) <= 4E(Y_i) by the product rule and (1.1).
*One common threshold.* For alp in [1/3,1/2] use (1.2) for each G_i in its own eigenbasis. The integral over alp of
E(1_[alp,1](G_i)) is at most the sum of w_(bk)|x_b-x_k| over pairs of eigenvalues with max(x_b,x_k) >= 1/3. On those pairs
1 <= 3(x_b+x_k), so their weight is at most 3*2*tr(G_i)/4 = (3/2)tr(G_i). Sum over i and use Cauchy-Schwarz:
the integral of sum_i E(1_[alp,1](G_i)) is at most ((3/2) sum_i E(G_i))^(1/2). The interval has length 1/6, so for some alp = alp_n
(9.1) P_i := 1_[alp,1](G_i) <= Q_i (i >= 1), sum_(i>=1) E(P_i) <= 6((3/2) sum_i E(G_i))^(1/2) -> 0.
Inside Q_i a discarded eigenvalue x is < 1/2, so 1 <= 2(1-x); hence tr(Q_i-P_i) <= 2tr(Q_i-G_i). Put P_0 = I - sum_(i>=1) P_i. Then
(9.2) tr(P_0) = tr(Q_0) + sum_(i>=1) tr(Q_i-P_i) <= 2 M_n, lim tr(P_0) <= F(t).
(9.3) E(P_0) <= sum_(i>=1) E(P_i) -> 0, since ||[u,P_0]||_2^2 = sum_(i>=1) (||P_0uP_i||_2^2+||P_iuP_0||_2^2) <= sum_(i>=1) ||[u,P_i]||_2^2.

## 10. Partial isometries from P_i into the window b_i

Let V_i = Y_i chi(G_i) P_i. On the range of P_i, G_i >= 1/3 and chi(G_i) = G_i^(-1/2), so V_i*V_i = P_i. Put Pi_i = V_iV_i*. Then
(10.1) Pi_i <= b_i by (8.1), and rank P_i <= rank Y_i <= rank f_i < (1+t) rank p_i < 2 rank p_i.
*Energy.* ||chi(G_i)|| <= sqrt 3 and E(chi(G_i)) <= 27E(G_i) by (1.2); the product rule for three factors gives
(10.2) sum_i E(V_i) <= 3 sum_i ( 3E(Y_i) + 27E(G_i) + 3E(P_i) ) -> 0.
*Leakage.* chi^2 <= 3, Q_i <= I, B_i^2 <= B_i give Pi_i <= 3Y_iY_i* <= 3 g_iB_ig_i. By (I3)(d) with e = e_n, for each fixed rho > 0,
sum_i tr(Pi_i(I-e_n)) <= 6K(g,rho)tr(I-e_n) + 6rho^2. First let n go along omega with rho fixed, then rho -> 0:
(10.3) sum_i tr(Pi_i(I-e_n)) -> 0. (The Pi_i need not be orthogonal to each other; only the P_i are.)

## 11. Reducing unitaries, and the half-rank test on every P_i

*Unitaries.* C_j = sum_(i>=0) P_iu_jP_i is a block-diagonal contraction. In each block extend the polar part to a unitary; this gives a
unitary w_j commuting with all P_i, C_j = w_j|C_j|, and ||w_j-C_j||_2^2 = tr((I-|C_j|)^2) <= tr(I-|C_j|^2) = ||u_j-C_j||_2^2. As w_j-C_j is
block diagonal and u_j-C_j is block off-diagonal, (1.4), (9.1), (9.3) give
(11.1) sum_j ||w_j-u_j||_2^2 <= 2 sum_j ||u_j-C_j||_2^2 = 4h sum_(i>=0) E(P_i) -> 0.
*Defect matrices.* For i >= 1 let Dl+_(j,i) = u_jV_i-V_iw_j, Dl-_(j,i) = u_j*V_i-V_iw_j*,
Z_i = (1/4h) sum_j ( (Dl+)*Dl+ + (Dl-)*Dl- ), and U_i = V_i*(I-e_n)V_i. All are positive with support in P_i, as w_j commutes with P_i.
Dl+ = [u_j,V_i] + V_i(u_j-w_j), and sum_i ||V_i(u_j-w_j)||_2^2 = sum_i tr((u_j-w_j)*P_i(u_j-w_j)) <= ||u_j-w_j||_2^2, because the P_i are
orthogonal. The same holds for Dl- by (1.1). With (10.2), (11.1), (10.3):
(11.2) sum_i tr(Z_i) -> 0, sum_i tr(U_i) = sum_i tr(Pi_i(I-e_n)) -> 0.
*Transport.* Let i >= 1, q <= P_i any projection with rank q <= rank(P_i)/2, and y = V_iqV_i*. This is a projection with rank y = rank q
and y <= Pi_i <= b_i. By (10.1), rank y < rank p_i. So if q != 0, y does not pass (3.1), as p_i had minimum rank among the nonzero
projections under this same b_i that pass. In all cases (q = 0 is trivial)
(11.3) beta tr(q) <= E(y) + 3tr(y(I-e_n)) = E(y) + 3tr(qU_i).
Multiplying out, [u_j,y] = V_i[w_j,q]V_i* + Dl+_(j,i) q V_i* - V_i q (Dl-_(j,i))*. The first term has 2-norm ||[w_j,q]||_2, since [w_j,q] lives in
P_i. The squared 2-norms of the other two are tr(q(Dl+)*Dl+) and tr(q(Dl-)*Dl-). The triangle inequality in the sum over j gives
sqrt(E(y)) <= sqrt(E_w(q)) + sqrt(2tr(qZ_i)), so E(y) <= 2E_w(q)+4tr(qZ_i). Insert this in (11.3):
(11.4) E_w(q) >= (beta/2)tr(q) - xi_i, xi_i := 2tr(Z_i)+(3/2)tr(U_i), xi_tot = xi_tot(n) := sum_(i>=1) xi_i -> 0.
(11.4) holds at every n, for all i >= 1 and all such q at once; xi_i does not depend on q. No limit is exchanged with a supremum over q.

## 12. Pruning, the choice of t, and the conclusions

At every n apply (I4) to (P_i), (w_j), theta = beta/2 < 1 and the xi_i. It gives R_i and z_j^(+/-) in M_(d_n).
(iii) and commutation: the z_j^(+/-) commute with all R_i, and every nonzero R_i, i >= 1, has scalar gap theta^2/64 = beta^2/256, for every n.
(i): sum_(j,+/-) ||z_j^(+/-)-u_j||_2^2 <= 2*(16h xi_tot/7) + 4 sum_j ||w_j-u_j||_2^2 -> 0, by (11.4) and (11.1), with t fixed.
(ii): tr(R_0) <= tr(P_0) + 16 xi_tot/beta <= 2M_n + 16 xi_tot/beta, and beta is fixed, so lim tr(R_0) <= F(t).

*From eps to t to c.* For t <= 1/256: k_t >= (256/257)(7/8)^2 > 3/4; sig <= (16/15)t^(3/2) <= t/15; so b_t <= 3t. With h_0 > 0.193 and
h_1 > 0.0376: v_t <= 16t, s_t <= 82t, q_t <= 98t. Hence
(12.1) F(t) <= 2(5002*98+82)t + 784 sqrt(t) <= 62100 sqrt(t).
Given eps > 0, use the whole construction with the ONE value t = min(1/256, (eps/62100)^2). Then F(t) <= eps, and
(12.2) c = beta^2/256 = (1/256)(t a^2/144)^2 > 0
depends only on a and eps. This proves the theorem. []

**What tends to 0 along omega, and what does not.** At fixed t these tend to 0: tr(I-e_n), eta_n, J_n, zeta_n, eng_n, the summed energies of
f_i, B_i, Q_i, Y_i, G_i, P_i, V_i, the distances w_j-u_j and xi_tot. Only s_n, r_n, V_n, H_n, mis_n, K_n, M_n (so tr(P_0), tr(R_0)) stay
bounded by multiples of t or sqrt(t). They never enter (i): this uses that the energy bound in (I2) is separate from the purity defect.
No claim is made for t = t_n -> 0, for a gap independent of eps, or for a gap of the compressed original u_j.
