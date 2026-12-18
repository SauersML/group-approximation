# Near the defects, without an upper bound for the second derivative

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [ND], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

Here *tau* is the tau_1 of EL. On a torus of side r, d(x) is the smaller one of the distance from x to D\* and r/2.
**Why it should be so.** Near the defects crystal and comparison crystal are bounded one by one. For that one needs to know how much the field moves, and convexity from below says it. An upper bound was used in two places: the lower bound of a variance, and the decay far away. In both the mean of a_c is enough.
**Least sure of:** the count for q > r in section 1 (b).

## 0. Setting
As in 6.1 to 6.6. H = H^A, convex, N = its mean, D_1 held. v = y - N in units kappa^(-1/2). c_0 = c(w1).
- (G3):  c_0 sum |u_e|^2 <= D^2g_c[u,u] <= C (1 + l_c) sum |u_e|^2,  l_c = longest edge of the cell at N + kappa^(-1/2) v.
- The h_B, for EVERY field and every cell c:  sum over c' of e^(c_3|c-c'|^alpha') sup |second derivative between c and c'| <= a tiny number. (The sum itself is assumed, since the cells at a given distance can't be counted in a pattern. It follows from the outer step: a term of step i with number m has at most C m (M rho_i)^3 sites, and (m M rho_i)^alpha' is small against m a_i.)
- D\* with its corners. A cell that isn't in D\* is good: N_c is within w/4 of a rotated regular cell.
- D = differences along bonds, K = ( c_0 D\*D + s )^(-1), value 0 on what is held. Hess >= K^(-1) for every field, so Cov <= K (Brascamp and Lieb).
Since E v = 0:  E exp( theta (1 + kappa^(-1/2)|D_c v|) ) <= C(theta) for each good cell.                (1)

## 1. Holding the corners of D\*, with the mean kept at N
C_\* = corners of D\* that aren't in D_1. Z = int e^(-H). Z_N = the integral with the corners C_\* held at N and with the linear term for which the mean of all other sites is N.
**Lemma 1.**  log Z <= log Z_N + C ( #D\* + 𝓛(D\*) ) + C log(kappa r).      The last term only on a torus where D_1 is empty. Then hold one corner of D\* first: all depends on differences only, so the others keep the mean N, and its place gives C log(kappa r). *It has to be a corner of D\*.* A new site far from D\* would add sum d(x)^(-3+tau) ~ r^tau to 𝓛, not a logarithm. If D\* is empty, there is nothing to do in sections 1 and 3.
*Proof* (author 1). (a) K = C_\*, F = the other free sites, t = (t_K, t_F), Z_t = int e^(-H - t.(y-N)).
- N is the mean before anything is held. So by Jensen  Z <= Z_t  for EVERY t.
- Choose t_F such that with the corners held at N the mean of F is N. This doesn't depend on t_K, and the integral is Z_N. Then choose t_K such that under e^(-H - t.(y-N)) the corners have the mean N. Both exist, as H is uniformly convex.
- Let p be the density of the corners under this last law. At N the term with t_K is 0, so p(N) = Z_N/Z_t. And log p is concave with N as its mean, so log p(N) >= E log p = - (entropy of p) >= -(1/2) log det(2 pi e Cov_t). A linear term changes no second derivative, so Cov_t <= G := the part of (c_0 D\*D)^(-1) on C_\*, D_1 held.
Hence  **log Z <= log Z_N + (1/2) log det(2 pi e G).**  Long cells of D\* never enter, and nothing has to be moved back. (Jensen AFTER the corners are held gives the opposite inequality.)
(b) *The determinant.* G has the value 0 on D_1 only. So N1 (ii), which is about functions that are 0 on all of D\*, doesn't bound its diagonal, and Hadamard's inequality alone isn't enough: a group of bad cells may hang on the rest by a thin neck. Instead: log det is the sum over the corners, one after the other, of (3/2) log( C . resistance to what is held already ), and the resistance is at most the distance along bonds. Take the order of a shortest spanning tree. Let n_q be the number of its edges with length in (q, 2q], q = 2^k. Join points of D\* at distance <= q; the *parts* are what hangs together then. There are at least n_q parts that have another part at distance in (q, 2q] and none nearer. On the way from such a part to the next one lies a site x at distance q/4 from it. The ball of radius q/8 around x is a piece of the lattice (N1 (i)), it belongs to this part alone, and it adds >= c q^tau >= c log(2q) to 𝓛(D\*).
  *On a torus, q > r.* Here distance means the true one, not d. The shortest path from such a part to the next one has a piece at distance between q/4 and 3q/8 from the part. On it lie >= c q/r sites with mutual distances > r/4, and D\* is at least r/4 away from each. So the balls of radius r/8 around them are pieces of the lattice (N1 (i)) and disjoint, also from those of other parts, which are more than q away. Each adds >= c r^tau to 𝓛(D\*), together c (q/r) r^tau >= c log(2q). A site in such a ball has a true distance between q/8 and q/2 to D\*, so it is counted for a bounded number of q only.
  So sum_q n_q log(2q) <= C 𝓛(D\*) + C #D\*. []

## 2. Decay without an upper bound
H_s = the held energy + l_s.v + (s/2)|v|^2, E_s v = 0, 0 < s <= 1, rho = s^(-1/2). L = the generator, S = (L + Hess H_s)^(-1), so Cov(X,Y) = E<grad X, S grad Y>.
**Lemma 2.** Let U = S(X + m), where X is a field that depends on v, and m is the fixed vector for which **E U = 0.** Let phi be a function on the sites with |phi(x) - phi(y)| <= c_3 min( |x-y|/rho, |x-y|^alpha' ) for |x-y| >= 1, c_3 = c_3(w1) small. Then
  **E sum e^(2 phi)|U|^2 <= C s^(-2) E sum e^(2 phi)|X|^2.**
*Proof.* Test (L + Hess) U = X + m with e^(2 phi) U. The fixed vector gives sum e^(2 phi) m.E U = 0. So
  E sum e^(2 phi)|grad_v U|^2 + E <D(e^(2 phi)U), a DU> + (h_B) + s E sum e^(2 phi)|U|^2 = E sum e^(2 phi) U.X.
*Cells.* phi changes by at most C c_3/rho on a cell. So the second term is at least half of E sum_c e^(2 phi) DU.a_c DU minus
  C c_3^2 s sum_c e^(2 phi_c) E (1 + kappa^(-1/2)|D_c v|) |U_x|^2,    x = corners of c.
**Long cells.** For each site x, by the entropy inequality, (1), and the log-Sobolev inequality (Hess >= s, so its constant is 2/s):
  E (1 + kappa^(-1/2)|D_c v|)|U_x|^2 <= Ent(|U_x|^2) + C E|U_x|^2 <= (2/s) E|grad_v U_x|^2 + C E|U_x|^2.
Times c_3^2 s this is a small part of the first and the last term on the left. (Cells with all corners held don't occur; all others are good.)
*Terms h_B.* e^(|phi_c - phi_c'|) <= e^(c_3|c-c'|^alpha'). By Schur's test they are a small part of the other terms. The right side is <= (s/4) E sum e^(2 phi)|U|^2 + s^(-1) E sum e^(2 phi)|X|^2. []

## 3. The sites near D\*
As in section 3 of the dislocation proof on main, called [D] here, with three changes. Var_s(v_i) = E_s|v_i|^2, Delta_i = Var_s(v_i) - (the same in the infinite crystal), d_x = d(x), on a torus at most r/2; as a function of x it still changes by at most 1 along a bond. Only sites that aren't held are summed; what a held corner would add to f_j is in Lemma 1.
*Weights.* w as in [D]: w = 0 on [0,1], 1 on [2,oo), int_0^2 (1-w(u)) u du = 0. The width may be any power of rho. I take  **w_s(i) = w( s^(1/2) d_i^(1-2tau')/C_1 )  for s <= 1,  w_s = w_1 for s >= 1;**  6 tau' <= tau. The far sites, w_s(i) not 0, have d_i >= (C_1 rho)^(1/(1-2tau')) >= rho^(1+2tau'). *They need this much room:* in 6.5 all sizes carry a factor (1 + h/rho^(1+tau'))^(-N), and at the edge of the ball, h ~ d_i, it has to be a negative power of d_i. As in [D], with Phi_i(s) = int_0^s (1-w_s'(i)) ds':  |Phi_i| <= C s, and Phi_i(s) = 0 unless d_i < d_s, where d_s^(1-2tau') = 2 C_1 rho.
  int_0^oo Delta_i ds = int_0^oo w_s(i) Delta_i ds - int_0^1 Phi_i Delta_i' ds + Phi_i(1) Delta_i(1) + (1-w_1(i)) int_1^oo Delta_i ds.
**The last two terms** (first change) occur for d_i <= C only. For s >= 1:  3/s - C/s^2 <= Var_s(v_i) <= 3/s, on the left by Cramer and Rao, Cov >= (E Hess)^(-1), as E a_c <= C at every cell that isn't held. So each such site costs C.
**The heat kernel.** p_t(x,x) = that of c_0 D\*D with value 0 on D\*, t >= 1. By N1 (ii) it is <= C (t^(-3/2) + r^(-3)). It is also <= C t^(-1/2), on every pattern, since the pattern is connected and D\* isn't empty, so every set of free sites has at least one border bond. So
    p_t(x,x) <= C t^(-3/2) + C min( r^(-3), t^(-1/2) ),   and   E|v_x|^2 <= C rho  for every s <= 1.            (2)
(In space the last term of p_t is absent.)
**The second term, crystal.** |d/ds Var| <= 2 K^2(x,x) <= C s^(-1/2) for each site. (All sites are alike, so it is Var(|v|^2)/(2n), and Var(|v|^2) <= 4 tr K^2 as below.)
**The second term, H.** Let F = sum Phi_i|v_i|^2, J = (1/2)|v|^2 + l_s'.v. Then sum Phi_i d/ds Var_s(v_i) = - Cov(F,J) and Cov(v,J) = 0. Divide J = J_n + J_f: J_n belongs to the sites with d_x <= 2 d_s, J_f to the others, each with its own linear part, so that Cov(v,J_n) = Cov(v,J_f) = 0.
- *Near part.* Only Cov <= K is used:  |Cov(F,J_n)| <= C s sum over d_x <= 2 d_s of K^2(x,x),   K^2(x,x) = int_0^oo t e^(-st) p_t(x,x) dt.  *Why:* taking the linear part off is a projection, so no variance grows. Let Phi be the diagonal matrix of the Phi_i. By Brascamp and Lieb Var F <= 4 E (Phi v).K(Phi v) = 4 tr(Phi K Phi Cov) <= 4 tr(Phi K Phi K) <= 4 sum Phi_i^2 K^2(i,i) <= C s^2 sum over d_x <= 2 d_s of K^2(x,x), whatever the signs of the Phi_i. In the same way Var J_n <= sum over d_x <= 2 d_s of K^2(x,x). Then Cauchy and Schwarz. The first term of (2) gives C s^(-1/2). Now d_x <= 2 d_s means rho >= rho_x := c d_x^(1-2tau'). So here a site costs at most
    int s . s^(-1/2) 1(rho >= rho_x) ds <= C rho_x^(-3) <= C d_x^(-3+tau).
  *The torus.* The last term of (2) adds, as int_0^1 s e^(-st) ds <= min(1, t^(-2)),
    C int_1^oo t^(-1) min( r^(-3), t^(-1/2) ) dt + C r^(-3) <= C r^(-3) log r.
  No gap is needed. This is <= C d_x^(-3+tau), as d_x <= r/2. A pattern wider than the torus has more sites than the torus, but 𝓛(D\*) counts them all.
- *Far part* (second change). U = S(grad F + m) with E U = 0. As Cov(v,J_f) = 0 and E U = 0,  Cov(F,J_f) = E sum over d_x > 2 d_s of U_x.v_x. Use Lemma 2 with a weight that depends **on the distance to D\* only:**
    phi(x) = c_3 [ (1 + (d_x - d_s)_+/rho)^alpha' - 1 ].
  It is 0 where F lives. For d_x > 2 d_s one has d_x/rho >= C_1 d_x^(2tau'), so e^(-2 phi) <= C d_x^(-20). Hence, with (2), by Cauchy and Schwarz,
    |Cov(F,J_f)| <= C rho ( #{d_x < d_s} )^(1/2) ( sum over d_x > 2 d_s of d_x^(-20) )^(1/2) <= C s^(1/2) #{d_x < d_s} + C s^(-3/2) sum over d_x > 2 d_s of d_x^(-20).
  Integrated over s <= 1: the first adds C rho_x^(-3) for each site, the second C d_x^(-19), as rho <= d_x there. **No pairs of sites are counted, and no power of r is left over.** (third change)
**Result.  sum_i ( int Delta_i ds - int w_s(i) Delta_i ds ) <= C 𝓛(D\*) + C #D\*.**  This is 6.6. What is left are the far sites, 6.5. []

## 4. What is used
D^2H >= c_0 D\*D for every field; a_c <= C(1+l_c) at good cells; N1 (i) and (ii) of 6.3; h_B small for every field. *Not used:* kernels, the cut-off, w3, an upper bound for a, the number of sites of the pattern in a ball, anything about cells of D\*.
*From memory, not opened:* Brascamp and Lieb 1976; log-Sobolev for uniformly convex energies (Bakry and Emery 1985).
