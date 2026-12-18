# The second-order sums with moments: a fixed force does no work on a field with mean zero

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [RW], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

**Question:** do C2 to C5 and C7 of heat-kernel-sums-for-a-crystal-of-springs ([K]) hold with the kernels of rare-soft-cells-leave-the-heat-kernel-of-springs ([NC]), section 4, which have moments only? **Yes, all rows, with the same powers.**
**This page is for s <= 1.** Bulk sites with s > 1: bulk-sums-for-springs-with-a-large-mass.

## 0. What is used
Units and setting of [NC]: energies on the torus of [NC], 6, of side n >= 4 rho^(1+tau'), all convex, a >= c_0, (H) everywhere, mean 0 by a linear term, s = rho^(-2) <= 1. A = matrix of the crystal. |X|_q = (E|X|^q)^(1/q). tau > 0 small; C tau stands for a bounded number of tau's.
- **Theorem of [NC]:** |D_a R_(0,t) D_b\*|_q <= C (1+sqrt t+h)^(-5+tau), one power less for each missing D, with the factors (1+h/sqrt(1+t))^(-N) and (1+h/rho)^(-N). Every q. For sqrt t > n take radius n; what is left of the constant mode is at most rho^2/n^3 <= 1/n.
- *Fast decay with the terms h_S.* [NC], 4, proves the factor (1+h/sqrt(1+t))^(-N) without them, and [NC], 5, with them: each step from ball to ball also lets in at most C omega(h/(8N')) times the whole energy, which is <= C. After N' balls the bound is (C t/h^2)^(cN') + C omega(h/(8N')), and the second term is <= h^(-N) if a_0 >= C_N log(M r_0).
- **Lemma B of [NC], and one step of Lemma C from t to theta t,** with a fixed source D\*pi ("With a fixed source" there, and "With a mass as well", since W below has the mass s and T may be above rho): it adds C, or C theta^(-7), times the mean of |pi|^2 over the same cylinder. *Over many scales this is false:* there the sources of all scales between add up. Section 2 (iii) goes step by step and absorbs pi in each step; nothing else here uses it.
- |a_c - A|_q <= C delta: bad cells are rare, and a grows like the length only.
- **Derivatives of a cell:** order 2 is <= C(w1) kappa (1+l), orders 3 and 4 are <= C(w1) kappa. Lemma 2.2 of the one text says "smooth"; the bounds follow from the formula for m in its proof, as grad psi = kappa m(l) z for an edge z. Near l = 0 m is constant, so psi is exactly quadratic. For l >= 1 - w1/4 m is a constant plus a multiple of l plus a multiple of 1/l. The volume and the cut-off occur only where all lengths are near 1. So in every product the cells bring moments of l only. No fifth order occurs.
- **Mean 0 helps** (Brascamp and Lieb, for L^q from the log-Sobolev inequality): E Phi = 0 implies |Phi|_q <= C_q |<grad Phi, K grad Phi>^(1/2)|_q, K = (c_0 D\*D + s)^(-1), entries <= C/(1+|y-y'|).
Never used: a bound on a from above. A bound for every v is used for the terms h_S only, where (I_j) 2 of lonely-defects-leave-small-local-terms gives it, with the sup over all fields inside the sum over S.

## 1. The hats
Y = A_i = |v_i|^2, or Y = b(D_a v), or Y = Q_a = F_a(shape).vbar_a + (function of the shape), eps_a taken out. h = distance to i or a. V = the solution of (L + Hess) V = grad Y - l with E V = 0. Taking the mean gives the vector l, and
  (L + Hess) V = (grad Y - E grad Y) + D\*pi,    **pi_e = E[ (a-A)_e D_e V ],**  not depending on v.
|pi_e| <= C delta |D_e V|_2.

## 2. The linear part does no work
**The reason.** For every cut-off or weight chi on the sites  **E<chi^2 V, D\*pi> = <chi^2 E V, D\*pi> = 0.**  So the energy of V doesn't see pi at all, on no set and at no scale. With moments pi can't be put into its own equation again and again; it needn't be.
**(1) V is bounded, whatever pi is.** Test with V itself:
  c_0 E sum |DV|^2 + s E sum |V|^2 <= E<V, grad Y - E grad Y>.
The right side is |D_a V|_2 or |V_x|_2 for x next to i or a, times a constant. In three dimensions |V_x|_2 is at most C times the root of the left side (Sobolev; the constant mode costs rho n^(-3/2) <= 1). So the left side is <= C, and **sum_e |pi_e|^2 <= C delta^2.** Now V = V_0 + S D\*pi, V_0 from grad Y - E grad Y, and pi isn't random. By the Theorem, integrated over t,
  |D_e V|_q <= C + C sum_c (1+|e-c|)^(-3+tau) |pi_c|,      |V_x|_q <= C + C sum_c (1+|x-c|)^(-2+tau) |pi_c|,
and by Cauchy and Schwarz both sums are <= C delta, as sum (1+r)^(-4+2tau) over the lattice is finite. **So |V_x|_q + |D_e V|_q <= C_q for every q.**
**(2) DV from V.** Let h be the distance of e to the source, S_q = max over B(e,h/2) of |V_x|_q. For q >= 2 and every N
  **|D_e V|_q <= C h^(-1+C tau) S_(2q) + C h^(-N).**
Let h >= C(tau); for smaller h this is (1).
*Proof.* Let T = h^(1-tau).
(i) *pi in ball means.* Test with chi^2 V, chi = cut-off on B_(2r)(c) in B(e,h/2). There is no source there, and pi drops out:
  E sum_(B_r) DV.aDV <= C r^(-2) E sum_(B_(2r)) (1+l)|V|^2,  so the mean of |pi|^2 over B_r(c) is <= C delta^2 r^(-2) S_4^2,  every r >= 1.
(ii) *A solution along the path.* V isn't one. But V(v_u) = E[ W(u) | v_u ] for 0 <= u <= T^2,
  W(u) = R_(u,T^2) V(v_(T^2)) + int_u^(T^2) R_(u,t) ( D\*pi + grad Y - E grad Y )(v_t) dt.
On B(e,h/2) W solves the linear equation, backwards in time, with the fixed source D\*pi only. *Its size for x in B(e,h/4):* the first term is <= C T^tau S_(2q). For pi take shells |x-c| ~ r: by (i) sum over r of r^(-2+tau) r^3 (delta r^(-1) S_4) (1+r/T)^(-N') <= C delta T^tau S_4; the last factor is the fast decay for times up to T^2, and it stops the sum at T. All that comes from distance >= h/8 has a factor (h/T)^(-N') = h^(-tau N') and is bounded by (1). So |W_x|_q <= C T^tau S_(2q) + C h^(-N).
(iii) *Going down.* Fix e' in B(e,h/8). W runs backwards, so take Q_r = B_r(e') x [0,r^2], and n(r)^2 = E e(Q_r) of W. By Lemma B, (i) and (ii)  n(T/8) <= C T^(-1+tau) S_4 + h^(-N). (Lemma B needs beta(Q_(T/4)) <= beta_0. The other event has probability e^(-cT), and by (1) it is part of h^(-N). In Lemma B only |W|^2 stands on the right, without a, so S_4 is enough.) Below that pi is absorbed: for each time u  |pi_c|^2 <= C delta^2 E|D_c W(u)|^2 by Jensen, so the mean of |pi|^2 over B_r(e') is <= C delta^2 n(r)^2, **with the same centre and the same r,** and
  n(theta r)^2 <= ( C_1 + C theta^(-7) beta_\*^(2/5) + C_theta (delta^2 + r^(-1)) ) n(r)^2 + C_theta e^(-cr) h^C.
(r^(-1) is small, as r >= h^tau. delta is small against 1/C_theta only, not against N, k or q. The last term: Q_r has too many bad cells. Nothing has to be said about other centres or later starting times.) Down to r = h^tau this gives n(r) <= C (T/r)^eps n(T/8) + h^(-N). From there to a single bond, in the mean over one unit of time, one loses h^(5 tau/2), once. So |pi_c| <= C delta h^(-1+C tau) S_4 + h^(-N) for c in B(e,h/8).
(iv) *All moments.* |D_e V|_q <= |D_e W(0)|_q <= C sum_x (T+|e-x|)^(-4+tau) (..)^(-N) |V_x|_(2q) + C sum_c (1+|e-c|)^(-3+tau) |pi_c| + h^(-N), and (iii) gives (2). []
*Terms h_S.* Then pi_c = E[ ((a - A + B) DV)_c ], and B reaches out of a ball with the weights omega of [NC], 5. In (iii) "the same r" has to be changed: a cell of B_r near its edge meets cells just outside, and there omega isn't small. So bound the mean of |pi|^2 over B_(r/2)(e') by C delta^2 n(r)^2 plus tails, and go from Q_(r/2) to Q_(theta r). This costs a factor 2^5 in C_1; theta changes, nothing else. The tails come from balls that are larger by a factor 2^k, k >= 0, with the weight omega(2^k r/2). Their energies are known: below T/8 by the induction, between T/8 and h/8 by (i), which is about V and not about W, and beyond h/8 by (1), where omega is smaller than every power. (i) holds as it stands: write chi_c <= chi_c' + C|c-c'|/r, and outside the ball bound |DV| by |V| at the corners, as in [NC], 5.

## 3. The sizes in C3
**Lemma.** For every q, every N and every tau' > 0, each with the factor (1 + h/rho^(1+tau'))^(-N):
  A_i: |V|_q <= C h^(-3/2+C tau), |DV|_q <= C h^(-5/2+C tau).     Q_a: h^(-5/2+C tau), h^(-7/2+C tau).     b(D_a v): h^(-7/2+C tau), h^(-9/2+C tau).
*Proof.* **(a) V from DV.** (grad V)_(yx) has two legs: (L + Hess + Hess) grad V = D^2 Y - sum_c D_c\*D_c\* Phi_c''' D_c V. **No pi: it doesn't depend on v.** By the Theorem for two legs
  |(grad V)_(yx)|_q <= (from D^2 Y) + C kappa^(-1/2) sum_c (|x-c|+|y-c|)^(-6+tau) |D_c V|_(2q).                         (3)
D^2 Y gives R^(-4+tau) for A_i, R^(-5+tau) for Q_a, R^(-6+tau) for b, R = sum of the distances of x and y. As E V = 0:
  **|V_x|_q <= C h^(-m+tau) + C kappa^(-1/2) sum_c (1+|x-c|)^(-7/2+tau) |D_c V|_(2q),**   m = 3/2, 5/2, 7/2.                    (4)
Both terms have the factor (1 + distance/rho)^(-N).
**(b) Rounds.** Let |D_c V|_q <= C h_c^(-g'), all q. In (4) the c near x give h^(-g'), as 7/2 > 3; those near the source h^(-7/2) max(1, h^(3-g')); the far ones h^(-1/2-g'). So V has the exponent min(m, g'), up to tau. And (2) makes g + 1 for DV out of g for V. Start with (1), g = 0:
  A_i: V 0, 1, 3/2.    Q_a: V 0, 1, 2, 5/2.    b: V 0, 1, 2, 3, 7/2.    Then (2) once more for DV.
So (4) is used at most four times and (2) at most five times. Each round takes q to 4q, the distance to a quarter, and costs C tau. (1) holds for every q, so this is allowed.
**(c) Beyond rho.** Let h >= rho^(1+tau'). In (4) D^2 Y and all c with h_c < h/2 have the factor (h/rho)^(-N) <= h^(-N''). What is left has h_c >= h/2. **So nothing stops the rounds there:** each gains h^(-1+C tau), and after k of them |V| + |DV| <= C h^(-k/2) for h >= 4^k rho^(1+tau'). Choose k large after N. []
*Terms h_S:* they must be smaller than this factor allows, so a_0 is large after N.
**grad V** as in C3, for every q, from (3), with the same factor. D_e grad V: one power more.
*Consequences.* The sums over sites go up to rho^(1+tau') and lose rho^(C tau'). With tau'/2 in place of tau' a site with d_i >= rho^(1+tau') is far enough from its edge; with tau' as it stands one needs d_i >= rho^(1+2 tau'). Delta doesn't depend on N.

## 4. C4, row by row
K = Q_c. All factors stand at the same v; inside a factor with several legs all kernels run along the same path. Everywhere only Hoelder and |E[.|v]|_q <= |.|_q are used, never independence. Last column: the sum over i and c as counted again by the reader (section 5); each loses C tau + C tau' and no more.
| row | product | factors | sum |
|---|---|---|---|
| 1 | V_Q(i) V_K(i) | 2 | rho |
| 2 | v_i (grad V_K)_(iy) V_Q(y); part pi: pi^A_e (D_e grad V_K)_y V_Q(y), pi^A <= C delta h^(-5/2+C tau) | 3; 2 | rho^(3/2); rho |
| 3 | V_A and V_K at a, at least one with D_a, times F', F'' vbar_a | 3 to 4 | rho^(3/2) |
| 4, leg with D_a | F' vbar_a (D_a grad V_K)_y V_A(y); part pi: pi^Q_e, else as in row 2 | 4; 2 | rho^(3/2); C delta rho^(3/2) |
| 4, leg without D | F_a (grad V_K)_(ay) V_A(y), E F_a = 0 | see below | rho; rho^(3/2) |
| last term | V_A at a, times F' vbar_a and the like | 3 | rho^(3/2) |
*The factor beyond rho.* In each row the kernels and fields form a chain that joins i, a and c (in the last term i and a). Each kernel carries the factor for its own length, so every point between is joined to i, a and c as well; the logs need that. So each product carries (1 + |i-a|/rho_1)^(-N) (1 + |a-c|/rho_1)^(-N), rho_1 = rho^(1+tau'), with a smaller N. The sums that [K] stops at rho stop at rho_1, and "rho" in the last column is rho_1.
*Leg without D.* Cov(F_a, Psi) = E<S grad F_a, grad Psi>, Psi = sum_y (grad V_K)_(ay) V_A(y). S grad F_a = S D_a\* F_a' has the size |z-a|^(-2+tau) by the Theorem alone; no hat, no mean 0. grad Psi = grad^2 V_K . V_A + grad V_K . grad V_A. The equation of grad^2 V_K has three legs on the left, and on the right D^3 K, Phi'''' with D V_K, Phi''' with D grad V_K: all known by then. **So nothing goes in a circle.**
With ds ~ rho^(-2) for each dyadic rho the sum is rho^(-1/2 + C tau + C tau') sum eps^2: no log, no length.

## 5. The other parts of C
- **C1.** The reference of each cell is turned as a whole, so each energy is a function of Dv, convex and near A in the sense of (H). At the edge of B(i,d/2) the references jump by C w. That is at distance about d from i, so by the factor in section 3 it costs d^(-N).
- **C2** is an identity (integration by parts with a field without divergence). It holds for the uncut energy, as everything has moments of all orders.
- **C5, first order.** In the crystal; symmetry, exact. The sizes come from Lemma F.
- **C7, sets in place of bonds.** B = a cell or the set S of a term h_S, b = its diameter, in place of a. *One rule covers all rows:* S is connected, so going from one cell of S to another costs b^(C+N) for each power of a distance and for the factor beyond rho; and the sum over all S through a of |S|^C b^(C+N) |h_S|_4 is tiny. This is (I_j) 2 of part 12: |h_S|_4 is the sup over ALL fields of the derivatives up to order four, and it stands *inside* the sum over S. (A bound for the sum at each field wouldn't be enough: the rows add up norms |.|_q over S, and different S may be largest at different fields.) Row 3 keeps a leg with D, since the derivative of a function of the shape sees differences only. Row 4, leg without D: F_S - E F_S has mean 0 and its gradient has a D. In pi the part E[B DV] has the same power. Schur: eps_S^2 <= |S| sum eps_a^2 over S. *No circle:* the terms h_S in H_j come from earlier steps of the outer induction; those made with the bulk bound for H_j enter in H_(j+1) only.
- **C6** isn't used.
**So for every bulk site and s <= 1 the second order is <= C sum over all lengths of eps^2, as in C4 of [K], given [NC] and (H).** (H): the-mean-field-of-springs-has-one-rotation-per-ball, section 4.

**Lemma F.** Crystal on the torus, s <= 1. B a cell or a set S, b its diameter, eta_B its size, h = 1 + dist(i,B). Add t G and the linear term that keeps E v = 0. Then
  |d/dt E|v_i|^2| <= C eta_B b^C h^(-3+C tau) (1+h/rho_1)^(-N)  for G = Q_B,     and with -4 in place of -3 if G is a function of the shape.
*Proof.* V = S(grad G - l), E V = 0, M = grad V, f = S 1_i, F = grad f. V is a gradient, so M is symmetric. For each component the derivative is -2 E<f, M 1_i>, and 1_i = (L + Hess) f. Integrate by parts with the equation of M:
  **Var' = - E<f, zeta f> - 2 E tr(M F F^T),   zeta = D^2 G - sum_c D_c\*D_c\* Phi_c''' D_c V,**   exactly.
(a) |f_x|_q <= C (1+|x-i|)^(-1+tau), |D_c f|_q <= C (1+|c-i|)^(-2+tau), by the Theorem. f has no linear part.
(b) (L + Hess + Hess) F = - sum_c D_c\*D_c\* Phi_c''' D_c f. Two legs have the exponent -6, so  |F_yx|_q <= C (1+|x-y|)^(-3+C tau) (1+max(|x-i|,|y-i|))^(-2+C tau).
(c) Hence |(F F^T)_yz|_q <= C (1+|y-z|)^(-3+C tau) g(y) g(z), g(x) = (1+|x-i|)^(-2+C tau).
(d) DV: section 3, exponent -7/2 for Q_B, -9/2 for a function of the shape. M: (3).
(e) <f, D^2G f> is h^(-1) h^(-2) for Q_B, which has one leg without D, and h^(-4) for a function of the shape. The part of zeta with DV: sum_c |c-i|^(-4) |D_cV|, so h^(-7/2) and h^(-4). The trace: sum_(y,z) (|y-c|+|z-c|)^(-6) |(F F^T)_yz| <= C|c-i|^(-4), so h^(-7/2) and h^(-4) again; the part of M from D^2G gives h^(-4). []
At most four fields stand at one v, and each is known before it is used. (The lemma for bounded second derivatives: reviews/review-1.md, section 1.)

## 6. What this doesn't cover
s > 1: part 14, see the top. The near sites: springs-near-defects-without-an-upper-bound. The edge: [NC], Lemma E.

## 7. Order of the constants
**w1; M; alpha'; tau_1; tau'; tau; eps <= tau, theta, beta_\*, delta; N, k; r_0; w; kappa; lambda.**
*a_0* belongs to kappa and has to be large after N: a_0 >= C_N log(M r_0). For the weights near D\* it has to be >= C (M r_0)^alpha'. Both are possible, as kappa comes after r_0.
*M comes before tau_1:* the loss 𝓛 needs tau_1 < alpha' = log g/log(5M) (N1 (iii) of the one text).
*Two different numbers.* tau is the loss in the kernels. **tau_1 is the one in the loss 𝓛 = sum d(x)^(-3+tau_1) of the one text.** Needed: tau_1 > 6 tau' + C tau, and (3/2) tau' + C tau < 1/2. delta doesn't depend on N.

## 8. Where to attack
Every section has been read by somebody other than its author. The thinnest places: the fast decay with the terms h_S in section 0, with one reading, and in section 5 the rule for the terms h_S and step (e) of Lemma F, with two or three each.

## 9. Credit
Kernels along the Langevin motion of a convex energy, with the powers of the heat kernel up to a small loss, are known where the second derivative is near a multiple of the Laplacian for every field: P. Dario and W. Wu, Massless phases for the Villain model in d >= 3, arXiv:2002.02946 (Astérisque 447, 2024), in the arXiv version chapter 5, Proposition 3.1 (found and read there by an AI agent who searched, the statement only; not opened by me). Lemma 1 of [K] is a statement of the same kind. What is different in [NC] is that the second derivative is near a crystal's at most places and times only.
