# Heat kernel sums for a crystal of springs, for springs with a cut-off

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [K], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

*Used from it:* B, and C1 to C5 with C7 as a list of rows. It is written for springs with a cut-off. For the true springs, where nothing is cut off, `second-order-sums-for-springs-with-moments` goes through all rows again with the kernels of `rare-soft-cells-leave-the-heat-kernel-of-springs`; that page also proves the sizes in C3, for which a "Lemma 2" is quoted here that isn't in this folder. C6 and "Edge" aren't used. Two sections, remarks on an older note and an old list of open points, are left out.

## What is shown, and what is not
**Shown,** with C depending on tau and delta, not on r or kappa: the second-order change of the fluctuations, summed over all lengths up to r, is at most C sum (s_e - sigma)^2, IF
1. the springs are cut off, so that Hess H = A + s + D* m(v) D with |m(v)| <= delta at EVERY v, and |U'''| <= lam;
2. the site i is in the bulk: dist(i,D) >= 4 R_s, R_s = C_1 rho log(2 rho) (with terms h_B: see "Notation"), with no defect in between;
3. the directions vary by at most delta in the ball used (C1), or, with C6, only: all bonds in it are strained by at most eps;
4. s <= 1 and rho = s^(-1/2) <= r.
**Not shown: "true springs at every length".** Uncut springs leave the allowed range with probability about e^(-c delta^2 kappa) per bond. So for them this reaches lengths with log r <= c delta^2 kappa, and no farther, until
the stretched bonds are summed as small clusters. Also not shown: sites near D, s > 1, rho > r, strained surroundings, a loss C|D| for a whole crystal, anything about the density.
The loss h^tau in the kernels is real (the fresh reader has an example with exponent -3 + 2 delta/3), so every use needs room in the exponent.

Notation as in `dislocations-hardly-add-weight-to-a-crystal-proof`: L = generator of the motion, S = (L + Hess)^(-1), h = distance, rho = s^(-1/2); D is a difference along a bond where it stands in a formula, and the set of defects where sites are counted. tau > 0 is as small as we like and may change from line to line; delta <= delta(tau). All kernels also carry e^(-c h/rho), not written.
**With terms h_B of earlier steps this factor is not true.** A term that couples two sites at distance L with strength exp(-c kappa w^2 L^alpha'), alpha' < 1, gives the kernel that size, and for large L this is more than e^(-c L/rho). True is the factor **exp(-c (h/rho)^alpha')**: conjugate with exp(c_3 ((1+|x|/rho)^alpha' - 1)). The exponent changes by at most c_3/rho along a bond and by at most c_3 rho_B^alpha' inside B, which h_B pays. It is used only to stop the sums at rho and at the edge. So then **R_s = C_1 rho (log 2rho)^(1/alpha')**, and near sites cost a power of log rho, which rho^tau pays (tau after alpha').

**Least sure of:** the sums in C4 (absolute values, by hand), and C6.

## B. Kernels along a path
**Lemma 1.** Let m_t, t >= 0, be any measurable family of matrices on the bonds, |m_t| <= delta, and R_t the solution of dR_t = -R_t (A + s + D* m_t D) dt, R_0 = 1. Then
  |D_a R_t D_b*| <= C (1+sqrt t+h)^(-5+tau),   |R_t D_b*|, |D_b R_t| <= C (..)^(-4+tau),   |R_t| <= C (..)^(-3+tau).
*Proof.* D (d_t+A+s)^(-1) D* is a parabolic singular integral. It is bounded on L^p(time x bonds) with the weight (1+sqrt|t|+|a-b|)^sigma, -5 < sigma < 5(p-1), 1 < p < infinity. m is a bounded
multiplication there. So the Neumann series converges for delta < delta(p,sigma). Start: cut off at times < 1; the source is then D* of something bounded near b. One point costs R^(5/p), as all
operators are bounded on the lattice at time steps of order 1. sigma/p -> 5. The other two: sum along rays; R_t D_b* has sum 0 because constants are preserved. QED
**Use.** e^(-t(L+Hess)) y (v_0) = E[R_t y(v_t) | v_0] with m_t = m(v_t) along the diffusion. **For several legs the path is the same, so R_t is the tensor product of the R_t of the legs.**
Hence the bounds of Lemma H with time (the powers and e^(-ch/rho); the fast decay in h/sqrt t is needed for the exponent -6, see the next line), for any number of legs, in every L^q, 1 <= q <= infinity, at every length, with t^tau in place of log r. In particular |S_2 D_b* D_b*| <= (..)^(-6+tau).
So (T*) holds at all lengths, and Lemma 2 with -9/2+tau.
*The exponent -6* (two legs without D at distances 1 and R from b) needs more than powers: conjugate with (1 + |x-b|/sqrt T)^N. The logarithm changes by at most N/sqrt T along a bond, so for t <= T the conjugated R_t is bounded on l^2 by e^(C N^2). The geometric mean with Lemma 1 gives C (1+sqrt t+h)^(-5+tau) (1+h/sqrt(1+t))^(-20), and the same for the others.
*Not only single bonds:* m may have entries between bonds a, a' of size delta e^(-|a-a'|^(alpha/2)); it is still bounded with these weights. That is weak place (b).

## C. True springs: second order without a log, by turning only
**C1. Path.** Fix i, ball B of radius dist(i,D)/2, directions R(x) with |R(x) R(i)^(-1) - 1| <= delta in B. eps_a := |s-sigma| near a + |D_a R| <= C (local strain).
R_th(x) = exp(th log(R(x)R(i)^(-1))) R(i),  W_th = R_th' R_th^(-1) on the sites, |D_a W_th| <= C eps_a. H_th = springs whose rest vectors are turned by R_th, with th times the stretch. These need
not come from a placement. H_0 = T_i, H_1 = M. **All H_th have Hess = A + s + D* m D, |m| <= C delta.** So part B holds for each of them.
Linear terms are free: they are chosen so that E v = 0, and every spring has mean tension 0.
**C2. Turning identity for every th, not only at th = 0.** With the field Xi(v)_x = W(x) v_x: no divergence, Xi|v_i|^2 = 0, Xi|v|^2 = 0, so Cov(|v_i|^2, Xi H) = 0. Hence, up to linear terms,
  Cov_th(|v_i|^2, dH_th/dth) = sum_a Cov_th(|v_i|^2, Q_a),   Q_a = U_a'(D_a v).(D_a W) vbar_a + (stretch at a) b_a(D_a v).      **|Q_a| ~ eps_a. Nothing grows.**
**C3. Hats.** For a function Y let Y^ = Y + (linear) with E S grad Y^ = 0, V_Y = S grad Y^. Then Cov(A,Q^) = Cov(A^,Q^), and along any path
  d/dth' Cov(|v_i|^2, Q_a^) = - kappa_3(A_i^, Q_a^, G^) + Cov(A_i^, explicit change of Q_a),    A_i = |v_i|^2.      (the changes of the linear terms drop out)
The linear part of A_i^ is D* pi with pi_e = +E[(U_e''-E U_e'') D_e V_A]; the same for Q.
*Sizes, from Lemma 2 (E V = 0), for Q = Q_a/eps_a, h = distance to a or i, R = the two distances added:*
  |V_Q| <= h^(-5/2+tau),  |D V_Q| <= h^(-7/2+tau),  |grad V_Q| <= R^(-5+tau) + lam sum_e (|x-e|+|y-e|)^(-6+tau) |e-a|^(-7/2+tau),
  |V_A| <= h^(-3/2+tau),  |D V_A| <= h^(-5/2+tau),  |grad V_A| <= R^(-4+tau) + lam sum_e (..)^(-6+tau) |e-i|^(-5/2+tau).
**C4. Second order.** Compare H_th with the crystal turned as at a (path R_(th,th') that contracts to R_th(a)); use C2 with W(a) = 0 at the middle of a. So
  Cov_th(|v_i|^2,Q_a) - Cov_crystal(|v_i|^2,Q_a) = sum_c [kappa_3 with Q_c] + O(eps_a) Cov(A_i^, observables at a).
In the last term: Xi also acts on Q_a itself, which gives eps_a^2 vbar U'' vbar without any D. Absolute values: |i-a|^(-3/2+tau), in sum over i rho^(3/2+tau). It is of the leading size.
  kappa_3(A,Q,K) = E<V_Q, D^2A V_K> + E<grad A^, (grad V_K) V_Q> + E<V_A, D^2Q V_K> + E<grad Q^, (grad V_K) V_A>.
Sum over i and over c within rho, a fixed, in units eps_a eps_c:
  1st: |i-a|^(-5/2) |i-c|^(-5/2)                                              -> rho
  2nd: sum_y (|i-c|+|y-c|)^(-5) |y-a|^(-5/2)                                  -> rho^(3/2);  part D* pi: rho
  3rd: |a-i|^(-3/2) |a-c|^(-7/2) + |a-i|^(-5/2) |a-c|^(-5/2)                  -> rho^(3/2)
  4th, leg D_a: sum_y (|a-c|+|y-c|)^(-6) |y-i|^(-3/2)                         -> rho^(3/2)
  4th, leg without D: factor U_a', E U_a' = 0. Absolute values give rho^(5/2), too much. Once more Helffer-Sjoestrand: E<S D_a* U_a'', grad((grad V_K) V_A)>, three legs:
       sum_(y,z) |z-a|^(-2) (|a-c|+|y-c|)^(-5) (|y-i|+|z-i|)^(-4)             -> rho
       sum_(y,z) |z-a|^(-2) (|a-c|+|y-c|+|z-c|)^(-9) |y-i|^(-3/2)             -> rho^(3/2)
         and grad^2 V_K has the sources U_e''' D_e* D_e* (D_e grad V_K), in three versions                                -> rho^(3/2)
each times rho^tau. The other parts with lam are of the same or smaller size (all recounted by both readers). Symmetric in a and c, so Schur's test applies:
**sum_i |second order| <= C rho^(3/2+tau) sum_a eps_a^2.**   With ds ~ rho^(-2) per dyadic rho: C sum rho^(-1/2+tau) sum eps^2 = **C sum_e (s_e - sigma)^2, no log, every length.**
T, T* and the formula for Var'' are not needed for this.
**C5. First order.** In the frame of a, the coefficient of the turning part integrates over th to R(x)^(-1)R(y) - 1 for a = (x,y), exactly, up to O(eps_a^2). It does not depend on i. So i and its mirror
image in the middle of a cancel, as before. The stretch part gives, by the symmetry of the bond, gamma (s_a - sigma), which sigma removes.
*Border.* By the formula for Var': |Cov_crystal(|v_i|^2, Q_a^)| <= eps_a h^(-3+tau): <f,D^2Q f> gives h^(-1) h^(-2); lam sum_e g(e)^2 |D_e V_Q| gives h^(-7/2); tr(M F F^T) gives h^(-4).
So rho^(-2+tau) sum_border eps_a <= rho^(-a) sum eps^2 + rho^(a-4+2tau) (volume of the border), and the volume is <= n rho^(3-alpha) log^C rho. Summed over rho: C sum eps^2 + C n.

**Edge.** The ball around i has the radius d_i/2, d_i = dist(i,D), as in C1, for every bulk site (d_i >= 4 R_s). What stands outside it enters i with the factor of the kernels at distance d_i/2. There are at most C k^3 rho^3 N_rho(D) sites with d_i ~ k rho, so the sum over i is <= rho^(-5) N_rho(D).
*First step, for every i:* replace the energy outside the ball by one whose second derivative is near that of a crystal, with the directions continued as in C6. Part B needs this, since its kernels are for an energy that is near a crystal's everywhere, and D or soft cells stand outside. The change of Var(v_i) is at most rho^C times the factor at distance d_i/2. For this only c <= Hess <= C is used: conjugate with the exponent of "Notation", whose steps c_3/rho are small against s^(1/2).
*Pairs i, i\* in C5* of which only one is a bulk site are the border there; they cost C sum eps_a^2 + C N_1(D) (reviews/review-1.md, sections 3 and 5).
*(Before, W was cut off at R_s for every i. That is wrong: each bulk site then makes an error that is linear in the strain, and in sum this is a volume. Example: all bonds stretched by the same small t, no defect.)*

**C6. Directions that travel far.** *If all bonds in the bulk around i are strained by at most eps <= eps(tau), condition 3 with delta is not needed.*
- *Small mean oscillation.* The mean oscillation of R over every ball inside is <= C eps (F. John; Friesecke, James, Mueller), though R itself may travel by C eps log h.
- *Lemma 1 still holds* for A replaced by D* a(R(x)) D, a smooth, R of mean oscillation <= C eps, constant in time (author 2, rare-defects-9, section 11, for (H')). Freeze at x: with T_R = D (d_t + A_R + s)^(-1) D* = sum_j c_j(R) K_j,
  Du = T_(R(x)) g + sum_j c_j(R(x)) K_j[ (a(R(x)) - a(R(.)) - m) Du ]. These are commutators [a(R), K_j], bounded by C_j eps on the weighted L^p (Coifman, Rochberg, Weiss), and c_j falls off fast.
  + With weights: e^(zb) w is in A_p for small z if w is, and Cauchy's formula in z gives the bound, also for parabolic cubes. b = a(R) doesn't depend on time.
- *Lower bound for Hess.* P = D* a(R) D + s is symmetric and D P^(-1) D* is bounded (p = 2). So |D P^(-1/2)|^2 = |D P^(-1) D*| <= C, that is <v,Pv> >= c|Dv|^2. No Korn inequality for turning frames is needed.
  + This presupposes P > 0. Go along the path R_h to a constant: on it |Du| <= C|g| whenever Pu = D*g, so Pu = 0 gives Du = 0, then su = 0. No eigenvalue passes 0, and at the end P > 0.
- *Path.* Let l(x) = max(R_s, |x-i|)/8. R_h(x) = mean of R, with a smooth weight (+ not a sharp ball), of radius min(h, l(x)), put back into the rotations; first from R to R_1, then h from 1 up. All R_h have mean oscillation <= C eps.
  With W_h = (d_h R_h) R_h^(-1): |D_a W_h| <= C h^(-1) (A_h eps)(a) for h <= l(a), A_h = mean over a ball of radius Ch. For h between l(x) and l(y), a = (x,y), only one end moves; as |l(x)-l(y)| <= 1/8, this adds C (A_h eps)(a) once.
  *Rolling up.* The last field R_l has |D_a R_l| <= C eps/l, so it varies by <= C eps on each shell |x-i| ~ u, u >= R_s. For u from d_i/4 down to R_s keep R_l for |x-i| <= u, and between u and 2u pass over to its mean over that shell. (Not from d_i/2: then the first shell would reach D.) Outside everything turns as a whole, so a bond changes only for u ~ |a-i|, and by at most C (A_(C|a-i|) eps)(a) in total (Poincare on the shell). Last the short way to a constant.
  Together: int |D_a W| <= C sum over dyadic h <= C(R_s+|a-i|) of (A_h eps)(a). For the comparison with the crystal turned as at a, turn everything back by a fixed rotation, so that W = 0 at a.
- *Second order.* C2 to C4 hold with these fields, since only |D_a W| enters. As |A_h eps|_2 <= C|eps|_2, the sum is <= C rho^(3/2+tau) log^2(R_s) sum eps^2; the logarithm of |a-i|/R_s is paid by the factor of the kernels. There is rho^(1/2) to spare.
- *First order.* R_h(x)^(-1) (D_a W_h) R_h(y) is the derivative of R_h(x)^(-1) R_h(y). So it adds up to R(x)^(-1)R(y) - 1 along this path as well, whatever i is.

**C7. Cells and small terms in place of bonds.** *No row of C4 changes.* The identity is in turning-a-crystal-costs-no-first-order-for-shapes: each term is a function Phi_B of the shape of a set B, and Q_B = F_B.vbar_B + (function of the shape), F_B = sum_x (W(x)-W_B)^T d_x Phi_B. I went through the rows with a replaced by B and c by B':
- each row is a product of powers of distances, so moving a leg inside B costs at most (2 rho_B)^C; the strength eta_B of h_B pays. For cells it is a constant.
- Q_B is linear in vbar_B, so row 3 has no term with two legs without D.
- row 4, leg without D: F_B has mean 0 at every point of the path (the hat takes its mean off), and its gradient has a D, since d_x Phi_B is a function of the shape. So the second use of Helffer-Sjoestrand works as for U_a'.
- fourth derivatives of Phi_B occur: D^3 Q_B, and D^4 Phi_B in grad^2 V_K.
- Schur: sum_B eta_B rho_B^C eps_B^2 <= C sum_a eps_a^2.
Another AI reader has redone all rows, with a table and without knowing of my check, and finds the same (reviews/review-2.md, section 2). *Nothing in C2 to C5 needs single bonds.*
