# The exchange of insides with small terms of many particles

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [E], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

*Used from it:* sections 2 and 3. The hypotheses (a) and (c) to (f) aren't used by EL, and of section 4 only one sentence on small balls near X.
*Not ours:* the exchange itself. Its proof follows section 10 of M. Jenssen and M. Michelen, Hexagon 2612.03436 (17 December 2026), as the page on main says; before them it is in Q. He, Hexagon 2612.01459, Proposition 12.3. No person has checked these texts. What this text adds are the small terms.
Written as changes to the page on main, insides-of-two-crystal-samples-can-be-exchanged(-proof), called EX. What is not mentioned is unchanged.

## 1. Statement
Units and lattice as in EX. L = layer of fixed shape between radius r and 2r, r >= r_0, r_0 absolute. l = r/N, N = (log r)^5, b* = r/(log r)^10.
**Energy.** H = sum_e U_e(D_e x) + sum_B h_B(x), with
- (a) |D^2 U_e(z) - e(x)e| <= C eps for ALL z, eps <= eps_0; U_e depends only on the direction of e.
- (b) h_B depends on x in the ball B only, not on adding a constant to x, and the family is invariant under the translations of the lattice.
  *Small balls,* radius b <= b*: sum_b b^5 sup|D^2 h_B| <= eps_0 (operator norm; one term for each radius that occurs).
  *Big balls,* radius > b*: the sum of sup|h_B| over all that meet the ball of radius 3r, or a torus of side C r, is <= 1.
  The h_B are twice differentiable, and the suprema are over ALL fields. Near the inside they may be missing or changed, but not within 2b* of L.
- (c) *Labels.* The exterior carries labels of the lattice next to L, else Z_id has no meaning. The sample is labelled in L and in a strip of width 2b* on the inner side of L.
- (d) *Finite.* Between the inside and L the energy confines the sample: Z_1 is finite, and so are the entropy and the mean energy of X.
- (e) *Outside the outermost cut* the energy may be anything, if it is the same in Z_1 and Z_id. X'_j takes it over from X unchanged. So a strip next to the exterior may keep its true springs.
**Shell energy.** ONE partition Pi of L into blocks with sides between l and 2l, and
  **T(x) = r^(-2) sum_(i in L) |(Pi x)_i|^2 + r^(-4) sum_(e in L) |D_e x|^2.**
The second term is new. For a typical sample it is about 1/r.
**Old sample:** any inside (particles, defects, energy), at distance >= r/2 from L; density f e^(-H)/Z_1, 0 <= f <= 1, f = 0 where T > T_0. (f) f may depend on the fields in L too: only log Z_1 = Phi(X) + E log f <= Phi(X) is used. **Exterior fixed and arbitrary.** Z_id = integral over ALL fields x inside, labelled by the lattice, same exterior.
mu = perfect crystal on the torus of side C r with this H, all fields, and the Gaussian term that fixes its position; F* = log of its integral.
**(E)**  log Z_1 <= log Z_id + max_P Phi(P) - F* + C (T_0 + log^5 r),
P as in EX: the old inside on the torus. C and r_0 depend on the shape of L only: not on r, M, kappa, eps, T_0, the exterior, the number of steps before.
So there is no condition r <= exp(c kappa eps^2), no bound on D_e x, and log^5 r in place of C(eta) R^(C eta).

## 2. The small terms
**Big balls.** Put h_B = 0 for them. This changes log Z_1, log Z_id, Phi(P) and F* by at most 1 each. From here on all balls are small.
**Convexity.** For a ball, |D^2h_B[v,v]| = |D^2h_B[v - mean, v - mean]| <= C b^2 |D^2h_B| sum_(e in B) |D_e v|^2, and a bond lies in C b^3 balls of radius b. So sum_B |D^2h_B[v,v]| <= C eps_0 sum_e |D_e v|^2, and (3) of EX holds on the space of all fields:
D^2H >= c sum |D_e v|^2. Hence Brascamp-Lieb and Talagrand, (4) of EX, hold with K = everything. Take Y = mu, without conditioning.
**The energy step, (5) of EX.** Let B be a small ball in L that does not cross a cut of Q_j. On B, lam = lam_0 + m, |m| <= C u b/d, since b/d <= (log r)^(-6) (d >= c r/log^4 r). X'_0 = X + lam_0 w, Y'_0 = Y - lam_0 w.
- |h(X)+h(Y)-h(X'_0)-h(Y'_0)| <= lam_0(1-lam_0) sup|D^2h[w,w]| <= C u b^2 |D^2h| sum_B |D_e w|^2: second derivative along the segment from X to Y.
- X' = X'_0 + m w, Y' = Y'_0 - m w: opposite changes, so only the difference of the two gradients enters, D^2h applied to (1-2lam_0)w. Cost
  <= C |D^2h| [ b (sum_B|D_e w|^2)^(1/2) (u b/d)(sum_B|w|^2)^(1/2) + (u b/d)^2 sum_B|w|^2 ] <= C b^2 |D^2h| sum_B ( u|D_e w|^2 + u d^(-2)|w|^2 ).
Sum over B: C eps_0 ( sum u|D_e w|^2 + sum u d^(-2)|w|^2 ). The first is absorbed by the gain c sum u|D_e w|^2, the second belongs to B in (5).
**Balls across a cut.** Within b* of a cut the depth is below s/(p log r), so phi is constant there, = e r^(-p). On such a ball lam - lam(cut) is 0 on one side and C r^(-p) on the other. With lam_0 = lam(cut) in {0,1} the first item is 0 and the second costs C r^(-p) |D^2h| b |D w|_B |w|_B.
Here w is also used up to b* outside Q_j. Both samples carry labels there, since Q_j has distance >= 2b* from the ends of L. The mean of all this is <= r^(-10)(T_0+1) by the next section.

## 3. No bound on D_e x is needed
EX used |D_e x| < eps kappa^(1/2) and |x_i| <= r^(1/2) in four places.
1. *Springs near quadratic:* now (a), for all z.
2. *X'_j and Y~'_j are allowed fields:* now all fields are allowed. The paragraph "Size of the new gradients" is dropped.
3. *Second moments at the cuts and for A_J.* If T <= T_0, then sum_L |D_e x|^2 <= r^4 T_0 and, by Poincare in the blocks, sum_L |x_i|^2 <= 2 r^2 T_0 + C l^2 r^4 T_0 <= C r^6 T_0. For Y the means are <= C r^3. For Y'_j = Y - lam w they are bounded by those of X and Y.
   So A_j <= C r^6 (T_0+1) for every j, and errors at the cuts are <= C r^(-40) r^7 (T_0+1). Take J = C log r with 2^(-J) <= r^(-7). Then 2^(-J) A_J <= C U.
4. *Finite entropy and energy of X:* L is bounded by T, the inside is a ball.
**One partition for all shells.** The cuts of the cubical shells Q_j lie at distances >= s_J >= c r/log^2 r > 2l from each other. So in each of the three coordinates one can put faces at all cuts and fill up with steps between l and 2l. This is needed so that T is ONE quadratic form with trace <= C log^5 r. (EX has J partitions; their sum
would have the norm J, and then Lemma 2.3 could not be used.)
Sections 2, 4, 5 of EX then go through word for word, with T_0 for T. In (4) Phi(Y) = F* exactly. []

## 4. What this means for the other steps
- **T needs its second term** also in 2.1 and 2.3. It costs nothing there: its norm against A is r^(-4), and its trace is C r^3 r^(-4). In 2.3 "P linear forms" has to read "trace P" (E_0[Q] = Q(M) + trace against a covariance). P <= 3|G| + C sum_k log^5 q_k, a little better than q^(3 eta).
- **3.4 has a gap which the second term closes.** The derivatives of w_X in v are moments of forces at the edge of the ball. These grow like |D v|, and v is arbitrary, so "|second and third derivatives| <= eps_j rho_j^(-6)" for EVERY v does not follow as written.
  *Repair:* count the bonds between L and the exterior in T. If w_X(v) is not 0, then |D x| <= r^2 T_0^(1/2) on them and in L. So the differences of v along the edge are at most kappa^C r^C n^C, and so are all forces, also the mean forces of the perfect filling. Then w_X and its derivatives are <= kappa^C r^C n^C e^(-n/4) for every v.
  T now depends on v, so use a smooth cut-off f(T/n) in place of T <= c_0 n; (E) allows it. "Joined" is then 1 - f, where T >= c_0 n/2.
- *Condition (b) from 3.4:* |D^2h_B| (operator) <= eps_i rho_i^(-3), so sum b^5|D^2h_B| <= C(M) sum eps_i rho_i^2, small for kappa large. Big balls: at most C r^3 for each scale, |h_B| <= rho_i^C exp(-c kappa eps^2 rho_i^alpha'/8) with rho_i >= c r/(M log^10 r). The sum is <= 1 for kappa >= kappa_0(M,eps,alpha'), for every r. Yes.
  Balls that are missing or cut near X: the small ones lie within C b* + 3 rho_i + C mu g^(j+1) of X (section 7 of the one text), so not within 2b* of L. The big ones are removed anyway.
- *Start:* rho_0 = r_0 and not 1.
- **Around which placement are the springs cut off?** (outside reading, section 4)
  *Forced:* one perfect lattice in L, outside L on the torus, in Z_id and in F*. The same functions U_e must stand in all four, and mu must be invariant under translations.
  *Free:* the inside. (E) allows any energy there, so true springs, or springs cut off around the placement of least energy on the torus.
  **Wrong would be:** "centre at the lattice of L everywhere outside D_1, and count balls where M is farther away as part of D_1". Two counterexamples:
  (1) a grain of radius rho, turned by a fixed angle: its rho^3 particles would each cost entropy, and only the surface, lambda rho^2, pays; (2) a ball of radius h without defects, turned slowly by eps/4: it has the energy kappa eps^2 h^3/log^4 h, and would cost C h^3.
- *Sorting the samples by their best lattice in L* costs C log(kappa r). The part log kappa is not in C log^5 r. The cost n >= c kappa eps^2 of the cluster pays for it.
- *With the smooth cut-off* "joined" means T >= c_0 n/2, so c_0/4 in 3.2 becomes c_0/8.
- **Not settled: the crystal outside all clusters.** While large defects are left there is no lattice for the whole system. Plan of author 2: true springs at every step, a centre only inside the proof for one ball. (E) fits that, by (e) and (f).

## 5. Not covered
(W). The bulk bound (C). The convergence in 3.4. Whether the pieces of part 4 with signs can stand in the inside: yes for the bound with absolute values, since f and the energy of the inside are arbitrary.
