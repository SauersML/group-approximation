# No cut-off: rare bad cells don't disturb the kernels

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [NC], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

**Why no cut-off.** Cutting the energy off and taking the rare cells out as small groups (part 8) breaks down inside very long terms h_S: too many groups fit into one of them (author 3; author 4 separately). So part 8 reaches only a fixed, very large length.
**What this text gives:** the kernels of heat-kernel-sums-for-a-crystal-of-springs (called K) for the true energy, with all moments, at every length. The bulk sums with them, and the sites near defects, stand elsewhere: section 7.

## 0. Setting
Units kappa^(-1/2). H convex, D^2H = D\*a(v)D + (terms h_S, section 5) + s. By (G3) a_c >= c_0 = c w1 and a_c <= C(1+l_c), l_c = longest edge of the cell c.
v_t = stationary motion for e^(-H), t in R; a = a(v_t). Z solves dZ/dt = -D\*aDZ. Q_t(c) = B_t(c) x (-t^2, 0]; the same statements hold with time reversed.
A cell is *bad* at a time if |a_c - A| > delta, A = one constant matrix.
  **beta(Q) = delta^2 + mean over Q of 1(bad)(1+l)^4,     e(Q) = mean over Q of DZ.aDZ.**
**(H) for a ball B:** there is one rotation R with |D_c(E y) - R| <= c delta for every cell c of B, y = the field. A = the matrix of the crystal of direction R. If an energy is given by references of its cells and has mean 0 (section 6, and the path from M to a crystal), this means: every reference in B is within c delta of R. The references needn't fit together.

## 1. Nearly a solution with constant coefficients
**Lemma A.** If beta = beta(Q_t) <= 1, there is a smooth h on Q_(t/4) with |Dh|^2 <= C e(Q_t), |h(x,q) - h(x,q')|^2 <= C |q-q'| e(Q_t), and
  mean over Q_(t/4) of |Z - h|^2 <= C beta^(2/5) t^2 e(Q_t).      C = C(w1).
*Proof.* G_t = kernel of e^(-tD\*AD), chi = cut-off, 1 on Q_(t/2), 0 outside Q_(3t/4), k = mean of Z. Test the equation for Z - k with chi(y,r) G_(q-r+s)(x-y), r <= q:
  sum_y G_s(x-y) chi (Z-k)(y,q) = h(x,q) - k + err(x,q),
  h - k = the terms in which a derivative falls on chi,     |err| <= sum over (y,r) of |(a-A)DZ| ( |DG_(q-r+s)| + t^(-1)|G_(q-r+s)| ).
- *h.* Where chi varies, (y,r) is at distance >= ct from (x,q). So h is smooth at the scale t, and |Dh| <= C t^(-1)(mean |Z-k|^2)^(1/2). A spatial mean of Z changes in time by at most C t^(-4)(sum DZ.aDZ)^(1/2)(sum a)^(1/2), so mean |Z-k|^2 <= C t^2 e. *In time:* the derivative in q also falls on the upper end of the integral. There stand Z-k and DZ at the single time q, at distance >= ct from x, so with a factor t^(-5) and t^(-4). Over an interval of length u <= t^2 they add up, by Cauchy and Schwarz, to at most C t^(-4) u^(1/2) t^(3/2) (t^5 e)^(1/2) = C (u e)^(1/2); the part with Z-k the same.
- *err.* |(a-A)DZ|^2 <= |(a-A)a^(-1)(a-A)| DZ.aDZ, and (a-A)a^(-1)(a-A) = a - 2A + A a^(-1) A is <= C delta^2 on good cells, <= C(1+l) on bad ones. By Cauchy and Schwarz sum |(a-A)DZ| <= C t^5 (beta e)^(1/2). The norm of DG_(.+s) in L^2(space x time) is <= C s^(-3/4). By Young's inequality mean |err|^2 <= C s^(-3/2) t^5 beta e. **Only sum DZ.aDZ occurs, never sup a.**
- *Smoothing.* mean over Q_(t/4) of |(Z-k) - G_s chi (Z-k)|^2 <= C s e.
Take s = beta^(2/5) t^2. (If s < 1, take s = 0; then t < beta^(-1/5), and the norm of DG is bounded.) []

## 2. Caccioppoli with long cells
V = Z - k, k any constant. Phi(r) = sup over times in Q_r of sum_(B_r)|V|^2 + sum_(Q_r) DV.aDV.
**Lemma B.** If beta(Q_r) <= beta_0(w1), then for every N  Phi(r/2) <= C_N r^(-2) sum_(Q_r)|V|^2 + C_N r^(-N) Phi(r).
*Proof* (the second reader's). Let r/2 <= r' < r'' <= r, d = r'' - r' >= 2, eta = cut-off between them, |D eta| <= C/d. Testing with eta^2 V gives Phi(r') <= C d^(-2) sum_(Q_r'') (1 + g)|V|^2, g = 1(bad)(1+l). By Hoelder with 10/3 and 20/7, and |V|_(20/7) between L^2 and L^(10/3),
  d^(-2) sum g|V|^2 <= d^(-2) (beta r^5)^(3/10) |V|_(10/3)^(3/2) |V|_2^(1/2),
and by Sobolev's inequality on Q_r'' the square of |V|_(10/3) is <= C ( Phi(r'') + r^(-2)|V|_2^2 ). So
  Phi(r') <= (1/2) Phi(r'') + C ( d^(-2) + beta^(6/5) r^6 d^(-8) ) sum_(Q_r)|V|^2.
Iterate with d_k = c q^k r, q^8 > 1/2, as long as d_k >= 2. The number of steps is log r/log(1/q), so the rest is r^(-N) Phi(r) with N large for q near 1. []
*The rest is harmless.* Let beta(Q_(2r)) <= 1, so sum a <= C r^5 there. As |dZ_x/dt| <= sum |aDZ|, each Z_x changes in Q_(2r) by at most C (sum a)^(1/2) (sum DZ.aDZ)^(1/2). So Phi(r) <= r^C ( e(Q_(2r)) + r^(-2) sum_(Q_2r)|V|^2 ), and r^(-N) pays for r^C.

## 3. From scale to scale
**Lemma C.** For every eps > 0 there are beta_\*(eps,w1) > 0 and C such that: if beta(Q_t(c)) <= beta_\* for all t in [X, R], X >= C, then
  sup over the last unit of time of |D_cZ|^2 <= C X^5 R^(2 eps) e(Q_R(c)),    **and  e(Q_r(c)) <= C (1 + X/r)^5 (R/r)^(2 eps) e(Q_R(c))  for all 1 <= r <= R.**
(The second one also for X > R: then it is trivial.)
*Proof.* Lemma B at r = 2 theta t with a suitable k, then Lemma A:
  e(Q_(theta t)) <= ( C_1 + C theta^(-7) beta^(2/5) + C_theta t^(-1) ) e(Q_t),   C_1 = C_1(w1).
Choose theta with 3C_1 <= theta^(-2 eps), then beta_\*, then C. Go down to t = X. This is the second bound for r >= X; for r < X the mean over Q_r is at most (X/r)^5 times the mean over Q_X. At t = X Lemma B bounds the supremum over the times by the sum over Q_X, which is X^5 times the mean. []
**With a fixed source.** Let dZ/dt = -D\*aDZ + D\*pi, pi a given function on the cells that doesn't depend on the path. *Then Lemma B holds with C times the mean of |pi|^2 over the same cylinder added on the right, and so does one step of Lemma C from t to theta t,* there with C theta^(-7). *Over many scales* the sources of all scales between add up:
  e(Q_r) <= C (1 + X/r)^5 [ (R/r)^(2 eps) e(Q_R) + sum over dyadic u in [r,R] of (u/r)^(2 eps) mean_(Q_u)|pi|^2 ].
(The mean over Q_R alone isn't enough: take pi on one single cell.)
*Proof.* Lemma B: testing with eta^2 V adds sum pi.D(eta^2 V) <= (1/4) sum eta^2 DV.aDV + C sum |pi|^2 + C d^(-2) sum |V|^2, as a >= c_0. Lemma A: err gets the part DG with |pi|, and the norm of DG in L^1(Q_t) is <= C t, so mean |err|^2 grows by C t^2 mean |pi|^2. pi also moves the weighted mean of Z over the ball, by at most C t (mean |pi|^2)^(1/2) in the time t^2. So mean |Z-k|^2 grows by C t^2 mean |pi|^2, and |Dh|^2 by C mean |pi|^2. For many scales iterate the step. []
**With a mass as well.** *The same holds, with the same constants, for dZ/dt = -(D\*aD + s)Z + D\*pi, 0 <= s <= 1, also on cylinders of a radius above s^(-1/2).* (Without a source the mass is only the factor e^(-st). With one this factor would move to pi, and on a cylinder of radius r it varies by e^(s r^2). And Z minus a constant k would have the extra source -sk.)
*Proof* (reader 11's). In place of the constant k take k(u) = k e^(-s(u - u_0)), u_0 = the first time of the cylinder, k = the weighted mean of Z over the ball at the time u_0. It has no differences and solves the equation, so Z - k(u) solves it, too. In Lemma B the new term s|Z - k(u)|^2 has the good sign. In Lemma A the test function chi G gets the factor e^(-s(q-r)), and with it the term s(Z - k(u)) of the equation cancels. (This s is the mass. The smoothing time of Lemma A, which has the same name there, gets no such factor, so the smoothing at r = q is as before.) A weighted mean of Z - k(u) changes in time by no more than before, as e^(-s(u-u')) <= 1. And h - k(u) is the same sum over the edge of the cut-off, with this factor. So its gradient is bounded as before, and in place of the bound in time stands |h(x,q') - k(q') - e^(-s(q'-q)) (h(x,q) - k(q))|^2 <= C |q-q'| e(Q_t) for q < q', with the same term for pi as above. For the next, smaller cylinder take k_2(u) = h(c,u_1) e^(-s(u-u_1)), c = its centre, u_1 = its first time. This gives one step of Lemma C with the same C_1, and the steps add up as before. []
**Lemma D (bad cells are rare).** Let (H) hold for B_R(c). Then for t >= 1
  **P( beta(Q_t(c)) > beta_\* ) <= C exp( -c beta_\* delta^2 kappa t ).**
So X(c) = the smallest X >= C that works in Lemma C has all moments, E X^p <= C_p, with C_p not depending on R.
*Proof* (author 3'). Bad implies |Dv_c| >= W := c delta kappa^(1/2), by (H). z_c = kappa^(-1/2)|Dv_c|. *Lemma on quadratic exponents* (2.3 of quadratic-exponents-for-rare-soft-cells): for small c' and every set G of cells E exp( c' sum_G |Dv_c|^2 ) <= C^|G|, since D^2H >= c_0 D\*D and F sees differences only. **So the long waves of v don't matter.**
(i) *Number of bad cells.* b_c = 1(|Dv_c| >= W)(1 + z_c^2), lam = c_3 W^2:  e^(lam b_c) <= 1 + e^(-cW^2) e^(c'|Dv_c|^2). Multiply out over sets of cells: E exp( lam sum_(B_t) b_c ) <= exp( C t^3 e^(-cW^2) ). By Jensen the same holds for the mean over the times of Q_t. So P( mean of b > beta_\*/C ) <= exp( -c beta_\* W^2 t^3 ).
(ii) *Long cells.* In the same way, with lam = c kappa, for each k >= 0 with 2^k <= t^(1/2):  P( mean over Q_t of z^2 1(z >= 2^k) > c beta_\* 2^(-2k)(1+k)^(-2) ) <= exp( -c beta_\* kappa t^(3/2) ). And the mean over Q_t of z^4 1(z >= t^(1/2)) has expectation <= C e^(-c kappa t), so by Markov it is above c beta_\* with probability <= C e^(-c kappa t)/beta_\*. Else the mean of z^4 1(z >= 1) is at most 4 sum_k 2^(2k) c beta_\* 2^(-2k)(1+k)^(-2).
(No maximum over continuous time is needed.) []
(If X comes out larger than R, put X = R. This is about rare motions. It doesn't replace (H).)
*More general:* a small share of cells at every scale may violate (H), if they aren't long. Not used.

## 4. The kernels
R_(0,t) = solution operator of dR/dt = -(D\*aD + s)R along the path. h = |a - b|.
Lam_a = 1 + the integral of |a| over the last unit of time before t, over the cells next to a; Lam_b the same for the first unit of time after 0 and b. X_a, X_b = the X of Lemma C, at (a,t) backwards and at (b,0) forwards in time.
**Theorem.** Let r_a, r_b >= 1 be such that (H) holds in B_(r_a)(a) and in B_(r_b)(b), and K_a = B_(r_a)(a) x (t - r_a^2, t], K_b = B_(r_b)(b) x [0, r_b^2) are disjoint. If there are terms h_S, let every cylinder around (a,t) that meets K_b have a radius >= c r_b (else make r_b smaller by a factor). Outside these two balls the energy may be any convex one with a >= c_0, defects and held sites included. Then for every path
  **|D_a R_(0,t) D_b\*| <= C (Lam_a Lam_b)^(1/2) (X_a X_b)^(5/2) (r_a r_b)^(-5/2 + eps),   and Lam_a, Lam_b, X_a, X_b have all moments.**
*In the bulk,* where (H) holds up to r = (1 + sqrt t + h)/8 on both sides:  E |D_a R_(0,t) D_b\*|^p <= C_p (1 + sqrt t + h)^(-(5-tau)p). With one D the exponent is 4 - tau, with none 3 - tau. C_p doesn't depend on any length. *On a torus* for sqrt t <= its side; for later times with one or two D take the largest radius that fits, with no D take the mean off first.
*Proof.* (0) *From Q_1 to one time.* In Q_1(c) each Z_x changes by at most C Lam_c^(1/2) (sum over Q_1(c) of DZ.aDZ)^(1/2), and at some time |D_cZ|^2 is at most C times this sum. So  sup over the last unit of time of |D_cZ|^2 <= C Lam_c sum over Q_1(c) of DZ.aDZ.  And that sum is <= C X_c^5 r^(2 eps) e(Q_r(c)): for X_c <= r by Lemma C, and for X_c > r put X_c = r; then it is trivial. **So nothing has to be said about large X.**
(i) Z = R_(0,.)D_b\*, and 0 before time 0. For |f|_2 = 1 with support in K_a:  sum f.a^(1/2)DZ = D_bW(0), W = solution of the backward equation with source D\*a^(1/2)f, so sum DW.aDW <= 1. In K_b W has no source. By (0), time reversed, |D_bW(0)|^2 <= C Lam_b X_b^5 r_b^(-5+2 eps). Lam_b and X_b depend on the path only, not on f. Hence sum over K_a of DZ.aDZ <= C Lam_b X_b^5 r_b^(-5+2 eps), and the same for every other set that doesn't meet K_b.
(ii) In K_a Z has no source. By (0) |D_aZ(t)|^2 <= C Lam_a X_a^5 r_a^(-5+2 eps) (that sum).
*Moments.* a <= C(1+l), and by (H) l_c has all moments next to a and b; Lemma D for X.
*Fewer D:* sum along a ray that stays where (H) holds, by Minkowski; on a torus compare with the mean, as the columns of R D_b\* have sum 0. []
**Corollary (the form in which the rows of K, part C, can use it).** *In the bulk, for every path and all t' < t:*
  **|D_a R_(t',t) D_b\*| <= W(a,t) W'(b,t') (1 + sqrt(t-t') + h)^(-(5-tau)),**
*W and W' depend on the path and on ONE end each, W looks back in time and W' forward, and all their moments are bounded, whatever a, b, t, t' and the length.* (W = C Lam^(1/2) X^(5/2), X taken for the largest radius for which (H) holds.) With one D less at a: the same with exponent 4 - 2tau, and W(a,t) replaced by W~(a,t) = sum over a fixed finite set of rays from a, and over the places a_k on them, of (1+k)^(-1-tau) W(a_k,t). It belongs to a alone, since (r+k)^(-5+tau) <= r^(-4+2tau) (1+k)^(-1-tau).
*So a product of kernels along one path is at most the product of the powers in K times a product of W's.* The sums over places and times are those of K. Hoelder's inequality is needed only for the W's and for the derivatives of the cell functions, which grow at most like a power of l. Conditioning on v_0 is Jensen's inequality.
**This works for systems: no bound by Nash, no maximum principle, no singular integrals.** Used of a: a >= c_0 everywhere, on bad cells too; the mean of 1(bad)(1+l)^4 on cylinders of radius >= X; Lam at the two ends. No upper bound for every path. *Rare* means rare in the motion: cells whose mean is bad are kept out of the balls by (H).
*Fast decay for t < h^2:* a further factor (1 + h/sqrt(1+t))^(-N), every N. In B_(h/2)(a) Z is 0 at time 0. Lemma B's proof on B_d x (0,t), without the time cut-off, gives for each of N' nested balls a factor C(t/h^2) + C beta^(3/10)(t/h^2)^(11/20). Take the geometric mean with the Theorem. (beta is needed on B_d x (0,t') for dyadic t' in [1,h^2] only; Lemma D has it, as Jensen works for any interval.)
*The factor from s:* s is a number, so R = e^(-st) R^(0) with R^(0) for s = 0 along the same path. (That is why Lemmas A to C are stated without s.) For h > rho = s^(-1/2) split at t = h rho. This gives (1 + h/rho)^(-N) for every N in place of exp(-c(h/rho)^alpha'). So R_s = rho^(1+tau'), N large after tau'. Near sites cost rho^(6 tau'), which rho^(tau_1) pays; tau_1 = the exponent in the loss sum d^(-3+tau_1), and 6 tau' + C tau <= tau_1.
*Several legs* run along the same path. Their product is split by the Corollary; for the two decay factors by Hoelder's inequality.

## 5. Terms h_S that reach across a cylinder
In the equation for Z stands also - D\*B(t)DZ, |B_(cc')| <= sum over the S that contain c and c' of |h_S|_4. By (I_j) 2 of lonely-defects-leave-small-local-terms: the S that contain c and have diameter >= r add up to at most omega(r) := exp( -c a_0 (1 + r/(M r_0))^alpha' ). **omega(r) r^p is tiny for all r >= 1 and every fixed p,** as a_0 is large against log r_0.
Tail(t) = sum over k >= 1 of (2^k t)^p omega(2^k t/8) e(Q_(2^k t)).
- *Lemma A:* the part of B inside Q_t has small norm S, and DG has norm <= C t in L^1(Q_t). It gives C S^2 t^2 e(Q_t); so delta >= S. From outside: t^2 Tail(t).
- *Lemma B:* S includes the factor |c-c'|^2. In sum D(eta^2 V).B DV write eta_c <= eta_(c') + C|c-c'|/d. The first part is absorbed, the second is <= C S d^(-2) sum |V|^2, as on a lattice |DV| is bounded by |V| at the corners. From outside: Tail.
- *Lemma C:* e(Q_(theta t)) <= (1/2) theta^(-2 eps) e(Q_t) + C_theta Tail(t). The larger scales are known when one goes down. So in Lemma C e(Q_R) is replaced by E = e(Q_R) + sum over dyadic r > R of r^p omega(r/8) e(Q_r). (Not by the supremum of e(Q_r) over r >= R: in step (ii) of the Theorem the large cylinders contain the source.)
- *Theorem:* in (i) the whole energy of W is <= 1, so the tails add at most r_b^(-20). In (ii) cylinders around (a,t) that don't meet K_b have the energy bounded in (i), and omega makes them small. Those that meet K_b have energy <= C and, by hypothesis, radius >= max(r_a, c r_b). So they add at most (r_a r_b)^(-20).
- *Step (0) of the Theorem:* dZ_x/dt has far terms, too. They add sum over k of omega(2^k/8) 2^(kp) e(Q_(2^k)(c)). For 2^k <= r the second bound of Lemma C makes this at most C X_c^5 r^(2 eps) e(Q_r(c)), as before; the scales beyond r are the tails just treated.
- *Fast decay:* each step from ball to ball also lets in at most C omega(h/(8N')) times the whole energy, which is <= C. After N' balls the bound is (C t/h^2)^(cN') + C omega(h/(8N')), and the second term is <= h^(-N) if a_0 >= C_N log(M r_0). From B_(h/4)(a) to the bond a: (0) and Lemma C with their tails. Cylinders inside this ball carry the bound just found. The larger ones have the weight omega(h/32) h^p and energy <= C. (Before time 0 put Z = 0; in B_(h/2)(a) this is a solution.) (By two outside readers, reader 1 and reader 8.) []

## 6. The first step of the path: another energy far away
i = a site of the bulk, d = d_i, s = rho^(-2), **d >= rho^(1+tau').** H = the energy as it is, R = the rotation of (H) for B(i,d/2).
**H' lives on a torus of the perfect lattice of side about 4d, nothing held, into which B(i,d/2) is put.** (It is a piece of the lattice, N1 (i) of the one text.) In B(i,d/2) its cells have the references of H, all others the crystal of direction R. Every term h_S gets a reference in the same way; terms longer than d are left out. References of cells needn't fit together, as each energy is a function of its own Dv. (With the pattern kept outside, cells would be missing there and D_1 held, and the Theorem couldn't be used for H' at all places.) The slow mode of the torus has variance <= C/(s d^3) <= C.
Each energy has the linear term for which its mean is 0. v, v' = their stationary motions with the same noise, z = v - v'.
**Lemma E.** For every N:  E |z_i|^2 <= C_N d^(-N).  So Var(v_i) changes by at most C_N d^(-N).
*Proof.* In B(i,d/2)  dz/dt = -(D\*aD + s) z - k, k = the difference of the linear terms, unknown but **a fixed vector.** chi = cut-off in B(i,d/2). The pair (v,v') is stationary, so
  0 = - E sum D(chi^2 z).aDz - s E sum chi^2|z|^2 - sum chi^2 k.E z,
**and the last term is 0, since E z = 0.** (Fact 2 of the-mean-field-of-springs-has-one-rotation-per-ball; the same force is treated there in section 5, a, for an energy with a cut-off.) Hence E sum_(B_r)( c_0|Dz|^2 + s|z|^2 ) <= C h^(-2) E sum_(B_(r+h)) a|z|^2.
*Long cells.* a <= C(1+l), l = the longest edge in v or v'. P(l > L) <= e^(-c kappa L^2) for L >= 4, and all moments of z are bounded. With L = 4 + (C_N log d/kappa)^(1/2) the cells longer than L add at most d^(-2N).
*Shells.* h = K rho, K^2 = C(1+L): the right side is at most half of s E sum_(B_(r+h))|z|^2, plus d^(-2N). There are >= d^(c tau') such shells between d/4 and 3d/8. So a term h_S that isn't the same in H and H' and touches a shell has diameter >= d/8. Terms h_S that differ or cross a shell are met by omega. []
*After this step* (H) holds everywhere on the torus, for every energy on the short path from DM to R. At its end stands the crystal on this torus; Lemma E once more, for two crystals, leads to the torus with which one compares. On the torus the powers of sqrt t hold as long as sqrt t <= its side; afterwards R tends to 1/(number of sites), but there e^(-st) is tiny, since the side is >= rho^(1+tau').
*In sum* over i and s the change is at most C_N times the loss. *The edge:* the references jump by up to C w at the edge of B(i,d/2), which isn't small against the strain. But this is at distance about d from i. **The factor of the kernels alone doesn't settle it:** the linear parts pi solve an equation of their own. [RW], section 3 (c), shows that all sizes there carry (1 + h/rho^(1+tau'))^(-N) as well. (An outside reader had asked for this.) So call a site bulk if d_i >= rho^(1+2tau'); then the edge gives d^(-N). *Pairs i, i\* of which only one is a bulk site* cost C sum eps_a^2 + C sum of d(a)^(-3+tau_1), if the weight of the sites varies on the scale rho^(1+2tau') too (the first reader's count, after reviews/review-1.md, sections 3 and 5).

## 7. What rests on what
The table at the top of the one text has the readers. In short:
1. **(H),** M = the mean of e^(-H^A), D_1 held, no soft cubes: the-mean-field-of-springs-has-one-rotation-per-ball, section 4.
2. **The rows of K, part C, with moments, s <= 1:** second-order-sums-for-springs-with-moments. *The linear parts pi of the hats* were the one place where kernels with moments didn't seem to be enough. They are: **pi is fixed and E V = 0, so pi does no work on V, on no set and at no scale.** It is the step E z = 0 of Lemma E, for V.
3. **Bulk sites for s > 1:** bulk-sums-for-springs-with-a-large-mass. *The torus without defects for very small s:* section 6.8 of the one text.
4. **Near sites:** springs-near-defects-without-an-upper-bound: the lower bound of the second derivative is enough.
5. *Not needed any more:* kernels with fewer D next to defects; the Theorem for two different radii.
**So every step of the bulk bound has a written proof. It counts as proved when the points marked unread have been read by somebody who had no part in them.**

## 8. Order of the constants, and what falls away
w1; M; alpha' = log g/log(5M); tau_1 < alpha'; tau', tau with 6 tau' + C tau <= tau_1; N; eps; theta, beta_\*, delta; r_0; w with C w <= c delta/2; kappa with C/kappa <= c delta/2; lambda. (M depends on w1 only, and alpha' on M. So M comes before all exponents.) a_0 >= C_N log(M r_0), because of the terms h_S, and a_0 >= C (M r_0)^alpha', for the weights near D\*; it grows with kappa.
*Falls away:* part 8 with its changes and Lemma 4, the terms h'_B, w3, the soft cubes, part 10, C6 of K. *Stays:* the exchange lemma, the count, the patterns, part 9 with the changes in part 12, section 5.
