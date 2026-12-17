---
rg: 2
id: few-patterns-force-finiteness-proof
kind: route
title: "Almost invariant pattern cells are close to a finite invariant partition, and the errors would need too many patterns"
target: few-patterns-force-finiteness
requires: []
---

Notation and Theorems A, B, C as in `few-patterns-force-finiteness`. The idea: the conditional expectation on the pattern cells is almost invariant under the generators, and by (T) under all of G at once. So most cells are close to the pieces of one finite invariant partition. The errors stay away from more than
half of the space for N steps, so they are exponentially rare; but around an exponentially rare event there are exponentially many patterns. So there are no errors.

## 1. Two facts on expansion

Let r = k^2/4.
**(1)** m(E) <= 1/2 implies m(SE u E) >= (1+r) m(E). *Proof.* v = 1_E - m(E) has |v|^2 >= m(E)/2 and is orthogonal to the constants, so some s has m(sE + E) = |s1_E - 1_E|^2 >= k^2 m(E)/2 (+ is the symmetric difference), and
m(sE - E) is half of it. Hence m(B_j E) >= min(1/2, (1+r)^j m(E)).

**(2)** If E is a union of cells of a partition P and m(E) > 0, then d_j >= m(B_j E)/m(E). *Proof.* The cell of x in P_j decides for each |g| <= j whether g^-1 x is in E. So a cell that meets B_j E lies in some gE and has measure at most m(E).

## 2. Proof of Theorem A

Constants: h = 1/1000 (small), D = (h/6)^2, e = (kD)^2/2, q = 1 + r. Steps 2 and 3 hold for every good cell; in Step 4 we take a small one. Fix N as in the theorem, d = d_N. "Cell" means cell of P_N of positive measure.

**Step 1, a Markov operator.** Let F be the space of functions constant on the cells, Q the projection to F, i.e. the conditional expectation. Q and sQs^-1 lie under the projection to the functions constant on the cells of P_(N+1), of
dimension at most (1+e)d. So tr(Q sQs^-1) >= d - ed and |sQs^-1 - Q|_2^2 <= 2ed in the Hilbert-Schmidt norm. Let T be the projection of Q to the operators that commute with G. By (T)

  |T - Q|_2 <= D sqrt(d).

T lies in the closed convex hull of the gQg^-1. So T is self-adjoint, keeps positive functions positive, T1 = 1, the integral of Tf is that of f, and |T|_2 <= |Q|_2 = sqrt(d).

**Step 2, good cells.** The sum over the cells A of |(T-Q) restricted to L^2(A)|_2^2 is |T-Q|_2^2 <= D^2 d. So for all but Dd cells it is at most D; call them good. Let A be good, a = m(A). Then |T1_A - 1_A|^2 <= Da, and as 0 <= T1_A <= 1 has integral a,

  (3) the integral of T1_A outside A is at most sqrt(D) a, and |T1_A - 1_A|_1 <= 2 sqrt(D) a.

*For every g in G: m(A n gA)/a is at most h or at least 1-h.* Let C = A n gA, c = m(C). T1_C <= T1_A and T1_C <= gT1_A, so by (3) the integral of T1_C outside C is at most 2 sqrt(D) a. And 1_C is in L^2(A), Q1_C = (c/a)1_A, so
|T1_C - (c/a)1_A|^2 <= Dc. So c - 2 sqrt(D) a <= (integral of T1_C over C) <= c^2/a + sqrt(D) c. With t = c/a: t(1-t) <= 3 sqrt(D), so t <= 6 sqrt(D) = h or t >= 1-h.

So K = {g : m(A n gA) >= (1-h)a} is a subgroup. *Its index is finite:* otherwise there are infinitely many unit vectors u_i = g_i 1_A / sqrt(a) with inner products at most h and |Tu_i - u_i| <= sqrt(D); but T is compact, so two of the Tu_i are close, a contradiction.
*There is a K-invariant A' with m(A + A') <= 8ha:* the projection f of 1_A to the K-invariant functions lies in the convex hull of the g1_A, g in K, so |f - 1_A|^2 <= 2ha; let A' = {f > 1/2}. Put a' = m(A'). For g outside K, m(A' n gA') <= 17ha,
so K is the stabilizer of A'. Let A'_i, i in I = G/K, be the translates, n = |I|.

**Step 3, the translates are disjoint.** The number of A'_i that contain x is constant by ergodicity, M say. The A'_i generate a finite G-invariant algebra; G permutes its atoms transitively, they have equal measure b. Let D_1, ..., D_u be the atoms in A', C_j = D_j n A. The vectors
1_(C_j) are orthogonal in L^2(A), so the sum of |T1_(C_j) - (m(C_j)/a)1_A|^2 is at most Db, and on A the sum of the L^1 norms is at most sqrt(a) sqrt(uDb) = sqrt(D a a') <= 2 sqrt(D) a. Outside A the sum of the integrals of T1_(C_j) is at most that of T1_A, sqrt(D) a.
The sets D_j - A have total measure at most 8ha, and replacing (m(C_j)/a)1_A by (1/u)1_A' costs at most 24ha in total. Altogether

  the sum over j of |T1_(D_j) - (1/u)1_A'|_1 is at most 33ha <= 40hub.

Call D_j *typical* in A' if its term is at most b/2; all but 80hu are. Carry this notion to the A'_i by G. If an atom were typical in A'_i and in A'_j, i not j, then |(1/u)1_(A'_i) - (1/u)1_(A'_j)|_1 <= b, but this is (2a' - 2m(A'_i n A'_j))/u > b. So each atom is typical
in at most one A'_i. Count the pairs (atom, translate containing it): nu = M times the number of atoms, and at least (1-80h)nu of them are typical, so (1-80h)M <= 1 and M = 1.

So the A'_i form a G-invariant partition J of O into n sets of measure 1/n = a'.

**Step 4, one cell for almost each piece.** At least (1-D)d cells are good and their measures add up to at most 1; choose A good with a <= 1/((1-D)d). Then n = 1/a' >= (1-9h)d. The vectors v_i = sqrt(n) 1_(A'_i) are orthonormal. The integral of T1_A' outside A' is at most sqrt(D)a + m(A - A') + m(A' - A), by (3), so <Tv_i,v_i> >= 1 - 20h (for i = 1, so for all i).
As |T|_2^2 <= d, also n(1-20h)^2 <= d, so n <= 2d. The sum of |(T-Q)v_i|^2 is at most D^2 d <= 2D^2 n, so for all but 2Dn of the i we have <Qv_i,v_i> >= 1 - 21h. This number is the mean over A'_i of m(B n A'_i)/m(B), B the cell of the point. So a part 1 - 210h of A'_i is covered by cells B
with m(B n A'_i) >= (9/10)m(B). Such cells for different i are different, there are at most d <= n/(1-9h) cells, so for at least (1-12h)n of the i there is exactly one. Let I_1 be the set of these i, B_i the cell, Y_i = B_i n A'_i. So m(Y_i) >= (1-210h)/n > 1/(2n), and the union Y of the Y_i has m(Y) > 1/2.

**Step 5, no errors at all.** Let P(x) be the cell of x in P. For |g| <= N, P(gx) is the same for all x in Y_i; call it w_i(g). If gi = g'i' with i, i' in I_1 and |g|, |g'| <= N, then gY_i and g'Y_i' are both more than half of the same piece, so they meet in positive measure, and w_i(g) = w_i'(g').
So there is a function v on I with w_i(g) = v(gi) for all i in I_1, |g| <= N. (Where no gi arrives, choose v arbitrarily; i itself arrives with g = 1.) Let E be the set of x in the piece i(x) with P(x) not equal to v(i(x)). For x in Y and |g| <= N, gx is not in E. So B_N E misses Y and m(B_N E) < 1/2.
Suppose m(E) > 0. By (1), m(B_N E) >= (1+r)^N m(E). E is a union of cells of P v J. As J is invariant, the N-th join of P v J is P_N v J, with at most n d_N <= 2d^2 cells. By (2), 2d^2 >= (1+r)^N, against the choice of N. So E is a null set, P is coarser than J, and P generates a factor of the finite G-set I. []

*Remark.* The step from "almost" to "exactly" is the last one: an error that is nowhere near most points is exponentially rare, and an exponentially rare event has exponentially many patterns around it.

**Finding N.** If log d_K <= cK with c < log(1+e)/2 and 4c < log q, K large, then there is an N between K/2 and K as in Theorem A: otherwise d_K >= (1+e)^(K/2); and 2d_N^2 <= 2exp(2cK) < q^(K/2). Then the factor has at most 2exp(cK) points.

## 3. Proof of Theorem B

Let X be infinite and log p(K) <= cK for infinitely many K, c small. (The constants are chosen in this order: y from k, then z = 2c.) P is the partition by the symbol at 1; it generates.
- *Ergodic invariant probability measures on X live on finite orbits*, by Theorem A.
- *There are only finitely many finite orbits.* Fix one large K as above. By "Finding N", every finite orbit has at most 2exp(cK) points, and there are finitely many configurations with orbits of bounded size.
Let X_0 be the union of the finite orbits, finite or empty, and Y = X - X_0, not empty. For some N_0 every point of Y has a translate in the open compact set U of those x whose pattern on B_(N_0) does not occur in X_0. (If the points of X_0 differ on B_t, take N_0 = t+1. If all translates of x look like points of X_0
on B_(t+1), these points fit together along the generators, and x is in X_0.) If X_0 is empty, U = X.

*A measure on Y.* For an open compact set V in Y let m_N(V) be the number of patterns on B_N of points of V. So 1 <= m_N(U) and m_N(V) <= p(N). For s in S and N large, m_N(V) <= m_(N+1)(sV), as the pattern of sx on B_(N+1) decides that of x on B_N. Let z = 2c and consider for j < K the sum of exp(-zN) m_N over j <= N <= K-1, divided by
its value at U. Let n_(j,K) be the result. Then n_(j,K)(V) <= e^z n_(j,K)(sV) + (error), and the error comes only from the upper end; it is at most e^z exp(-zK) p(K) exp(zj), which tends to 0 along the special K for fixed j. V lies in finitely many translates gU, and n_(j,K)(gU) <= e^(z|g|) + (error) by repeating this inequality; so the numbers n_(j,K)(V) stay bounded. Let K, then j go to infinity along suitable sequences. Disjoint compact open sets have different patterns on B_N for N large, so the limit n is additive. It is a Radon measure on Y with n(U) = 1 and, first for compact open V and then for Borel sets,

  (4) n(V) <= e^z n(sV) for all s in S and Borel sets V.

*Expansion.* G acts on L^2(Y,n) by (gf)(x) = f(g^-1 x) (d(gn)/dn)^(1/2). If f is a nonzero invariant vector, |f|^2 n is a finite invariant measure on Y, and an ergodic component gives a finite orbit in Y, a contradiction. So there are none. For E of finite positive measure let n(sE - E) <= y n(E) for all s; by (4)
|s1_E - 1_E|^2 <= ((e^(z/2) - 1)^2 + 2e^z y) n(E). If z and y are small against k, this contradicts (T). So with such a y, n(SE u E) >= (1+y) n(E) for all E of finite positive measure.

*Count.* So n(B_j U) >= (1+y)^j. The pattern of x on B_(N_0+j) decides for each |g| <= j whether g^-1 x is in U. So the points of B_j U with one pattern lie in one gU, of measure at most e^(zj). So p(N_0+j) >= ((1+y)e^-z)^j for all j. If c is so small that log(1+y) - 2c > c, this contradicts log p(K) <= cK. []

## 4. Proof of Theorem C

W is the space of all limits of translates of R, X the set of S in W with 1 in S. D is the open compact set of S in W that contain some (x,1), |x| <= L. H acts properly on W; every H-orbit w meets D, and if S and hS are in D, then |h| <= C. (C stands for constants that depend on L.) Let S[r] be the part of S over the ball B_r of G. H respects this: (hS)[r] = h(S[r]).
For w in W/H let t_M(w) be the finite set of all S[M], S in w and D. For M >= L it is decided by S[M] for any one S in w and D: hS is in D exactly if S contains some (x,h^-1) with |x| <= L. If t_M(w) = t_M(w') for all M, then w = w' (finite sets). t_M(g^-1 w) is decided by t_(M+|g|+C)(w), and t_M has at most C p_R(CM+C) values.

So w -> (g -> t_M(g^-1 w)) maps the compact space W/H continuously onto a subshift X_M over G, with at most C p_R(C(M+j)+C) patterns on B_j. Let log p_R(K) <= cK for infinitely many K, c small. By Theorem B each X_M is finite. Fix such a K, large, and M = j about K/(2C). (First all X_M are finite, for fixed M and j to infinity; then K and M are chosen, M/2 >= L.) By "Finding N" each orbit in X_M has at most C exp(cK) points.
By (1) its Schreier graph has diameter at most C' cK + C', C' depending on k.

*Claim: W/H -> X_M is injective.* Let w, w' have the same image i. At g = 1 this says t_M(w) = t_M(w'), so there are S in w and D, S' in w' and D with S[M] = S'[M]. The stabilizers Stab_H(S[u]) decrease with u and have at most |B_C(H)| elements, so they drop at most log_2 |B_C(H)| times. If c is small, there are numbers u <= M and Z > 4(diameter + L + C + 2) with u - Z >= M/2 and
Stab_H(S[u-Z]) = Stab_H(S[u]). Suppose S and S' agree over B_v for some v >= M. Let z = (g,h) be in S, |g| = v+1. Walk from g towards 1 for a length of about u - Z/2, and from there by at most the diameter to a point g_1 with g_1^-1 i = i. So |g_1^-1 g| <= u and |g_1| <= v - u + Z - L - C. There is a point (g_2,h_2) in S with g_2 within L of g_1; it is also in S', as |g_1| + L <= v. Let
f = (g_1,h_2). Then f^-1 S and f^-1 S' are in D and lie over i. So (f^-1 S)[M] = h_a S[M] and (f^-1 S')[M] = h_b S[M] with h_a, h_b in H. They agree over B_(u-Z), so h_b^-1 h_a is in Stab_H(S[u-Z]) = Stab_H(S[u]), so f^-1 S and f^-1 S' agree over B_u. So z is in S'. By symmetry (S[M] = S'[M], so the stabilizers are the same) S and S' agree over B_(v+1). By induction S = S'. []

So W/H is finite. Each w has at most C elements in D, and X lies in D. So X is finite and p_R is bounded. []
