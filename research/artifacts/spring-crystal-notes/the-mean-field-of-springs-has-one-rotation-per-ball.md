# The centre is the true mean: badly strained cells pay, and each ball has one rotation

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [RM], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

*One thing counts differently in EL:* the Proposition (price) gives h^3 for a ball that is a piece of the lattice. If the ball closes up on itself, only h is shown; see 6.2 of EL.

## 1. Setting
Notation of the one text (defects-in-a-spring-crystal-summed-at-every-length). D0 = D_1 and A. On cells of A the energy is g^A_c = (1-eta) g_c + eta p (vol_c - v_c), so that 1(out) e^(-g_c) <= e^(-c a_0) e^(-g^A_c), and g^A is still convex as in (G3). H_A = H_j with g^A on A. Second derivative >= c kappa w1 sum (1+l_e)|u_e|^2.
**M = mean of e^(-H_A), D_1 held. v = y - M, so E v = 0 at every site.**

## 2. Same noise
c = a cell at distance h from D0, B_q = ball around c, q <= h/2. L = a homogeneous crystal x -> Fx + a, F within s\* of a rotation. y0 = sample of H_j on a torus around L (side 8q, one far site held); its mean is L, by translation and inversion. v0 = y0 - L, p = M - L, z = v - v0. **E v = E v0 = E z = 0.** By Brascamp and Lieb Dv and Dv0 have the moments of a Gaussian of variance C/kappa, whatever D0 is. (v itself needn't: a pattern may close up on itself far away with a short period, and then the whole ball moves easily.) **B_q has to be a piece of the lattice,** as y and y0 get the same noise there.
**Lemma 1.**  E sum_(B_(q/2)) |Dz|^2 <= C ( q/kappa + sum_(B_q) (|Dp|^2 + |Dp|^3) ).
*Proof.* Langevin motions of both, same noise in B_q, stationary pair. dz/dt = -(grad H_A(y) - grad H_j(y0)), without noise. Let z\* = the mean of z with weight chi^2, for each sample and time. As sum chi^2 (z - z\*) = 0, the change of z\* in time drops out, and
0 = E sum chi^2 (z - z\*).(grad H_A(y) - grad H_j(y0)). On a cell the difference of the forces is a_c (Dp + Dz), a_c between c kappa w1 m and C kappa m, m = 1 + lengths of y and y0, the same m on both sides. Hence E sum chi^2 m|Dz|^2 <= C E sum ( |Dchi|^2 m|z-z\*|^2 + chi^2 m|Dp|^2 ). E m|z-z\*|^2 <= C(1+|DM_c|)/kappa: v_x minus its weighted mean is sum g.Dv with g in the ball and sum |g|^2 <= C, so Brascamp and Lieb need the energy inside the ball only. And there are q^3 sites with |Dchi|^2 = C q^(-2). []
**Any fixed force on the right drops out, as E (z - z\*) = 0.**

## 3. From scale to scale
**The equation for M.** E grad H_A(y) = 0. So grad H_j(M) = D\*b, b_c = -E(force on c, minus its Taylor polynomial of first order at M), as E Dv = 0. The same for L with b^L, and D\*b^L = 0. With beta = b - b^L:
  grad H_j(M) - grad H_j(L) = D\*beta,     |beta_c| <= C ( min(1,|Dp_c|) + kappa^(1/2) (E|Dz_c|^2)^(1/2) ),   |beta| <= C.
With U(q)^2 = min over L of the mean over B_q of |Dp|^2 + |Dp|^3, Lemma 1 gives
  mean over B_(q/2) of |beta/kappa|^2 <= (C/kappa) ( U(q)^2 + 1/(kappa q^2) ).                                      (1)
**The error at scale q has a factor 1/q, so it can be summed over the scales, and nothing drifts.**
**Lemma 2.** There are absolute s\*, t, q_1 and kappa_0 (they depend on w1) such that U(q) <= s\*, q >= q_1, kappa >= kappa_0 imply  **U(tq) <= t^(1/2) U(q) + C/(kappa q).**
*Proof.* M - L solves a monotone equation with quadratic and cubic growth and right side D\*beta. Caccioppoli and Sobolev-Poincare give for V = |Dp|^2 + |Dp|^3 a reverse Hoelder inequality, so by Gehring mean V^(1+e) <= C (mean V)^(1+e) + C mean |beta/kappa|^(2+2e) on half the ball. Compare with the solution of the linear equation of the crystal L with the same boundary values. Linearising costs <= C kappa |Dp|^2; tested with the difference in L^3 this gives an error <= C mean |Dp|^3 + C mean |beta/kappa|^2, and mean |Dp|^3 <= C U^(2+2e) + C mean |beta/kappa|^2. For the linear equation the excess falls by C t. Use (1). []
*Terms h_S.* Inside the ball their second derivatives change the coefficients a little. Those that stick out of B_q add a force <= exp( -c a_0 (1 + q/(M r_0))^alpha' ), which is less than 1/(kappa q) for every q, since kappa is chosen after w and r_0.
**Iteration.** q_k = t^k q_0, U(q_0) <= s\*/C. Then
  U(q_k) <= t^(k/2) U(q_0) + C/(kappa q_k),     and the sum of all U(q_k) with q_k >= q_1 is <= C ( U(q_0) + 1/kappa ).            (2)
For the first: the errors C/(kappa q_j), j < k, are q_j^(-1) = t^(k-j) q_k^(-1), a geometric series. The best F changes from q_k to q_(k+1) by at most C (U(q_k) + U(q_(k+1))), so in all by at most C (U(q_0) + 1/kappa). So F stays within s\* of a rotation if it starts within s\*/2, and Lemma 2 can be used at each step (first added line).

**Proposition (price).** Let no rotated regular cell be within w/4 of M_c. Then sum of G^(M) over B(c,h/2) is >= c w^2 kappa (1+h)^3.
*Proof.* If not, the mean of dist^2 + dist^3 over B(c,h/2) is <= C c w^2, by (G4). Rigidity (Friesecke, James, Mueller), in L^2 and in L^3, gives two rotations, at distance <= C (c w^2)^(1/3) from each other; the cube of this is <= C c w^2, so one rotation does for both (second added line). So U(h/2) <= C c^(1/2) w. By (2) M_c is within C (c^(1/2) w + 1/kappa) < w/4 of a rotation. For h < q_1 the cell c alone pays. (If B(c,h/2) isn't a piece of the lattice, take the largest ball around c that is; if it closes up on itself, every closed line pays: N2 (i) of the one text.) []
**D\*** = D_1, A and these cells, with their corners. d_i = distance of i to D\*.

## 4. One rotation on the whole ball
**(H)** *For every site i with d = d_i there is ONE rotation R with  |D_cM - R| <= C (w + 1/kappa)  for every cell c in B(i,d/2). C depends on w1 only, not on d.*
*Why.* A field that is only strained by w may turn by w log d on the way. M solves an equation, and then the rotations of small balls can't drift away from that of the large one.
*Proof.* In B(i,3d/4) no cell is in D\*, so each D_cM is within w/4 of a rotation. All stars there are fcc, so chains of bonds give a map phi from the ball of radius 3d/4 in the lattice onto it, and we work with M o phi on the lattice. (For the equation of M phi needn't be one-to-one, as it is local. For Lemma 1 the ball must be a piece of the lattice. The balls used below are B(c,q) with c in B(i,d/2) and q <= d/4; there it follows from N1 (i) at c, since d(c) >= d/2.)
1. *One rotation in the mean.* By rigidity in L^2 and L^3 there is a rotation R with mean over B(i,3d/4) of |DM - R|^2 + |DM - R|^3 <= C w^2. (Two rotations at distance <= C w, the cube of it <= C w^2.)
2. *Start at every point.* Let c be in B(i,d/2). B(c,d/4) lies in B(i,3d/4) and has at least the share 1/27 of its volume. So with L = the crystal of direction R:  U_c(d/4) <= C w, and the best F for B(c,d/4) is within C w of R. For small w this is <= s\*/C.
3. *Go down.* If d/4 >= q_1, use (2) around c from q_0 = d/4 down to a radius q_K between t q_1 and q_1. The distance of c to D_1 and A is >= d/2, so Lemma 1 and Lemma 2 may be used for all these radii. The best F changes in all by at most C (w + 1/kappa). In the last ball |D_cM - F| <= C q_1^(3/2) U(q_K) <= C (w + 1/kappa). So |D_cM - R| <= C (w + 1/kappa).
4. If d/4 < q_1, the ball in 1 has a bounded number of cells, and 1 gives it directly. []
*In the kernel theorem* (rare-soft-cells-leave-the-heat-kernel-of-springs) (H) is needed with c delta on the right: choose w with C w <= c delta/2 after delta, then kappa. *On the path* from M to the crystal of direction R, exp(th log(R(x)R^(-1))) R with th times the stretch, every reference is within C (w + 1/kappa) of R, too.

## 5. Where to attack
1. Lemma 2 on the lattice down to the fixed radius q_1, and the reverse Hoelder step.
2. The terms h_S that stick out, for small q. (The second reader: right as written.)
