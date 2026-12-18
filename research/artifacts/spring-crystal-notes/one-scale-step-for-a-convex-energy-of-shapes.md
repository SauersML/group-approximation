# One step from scale to scale, for a convex energy that sees shapes only

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [P3], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

*Used from it:* sections 1 to 3, and in section 4 the statement (C_j). *Replaced:* in section 4 "Taking out", "Long terms" and "Derivatives" by `lonely-defects-leave-small-local-terms`; the counting by Lemma 5.1 of EL; the number of patterns by Lemma N3 of EL.
**Idea.** The volume of the crystal between fixed particles is fixed (author 1, hidden convexity). Use this cell by cell: springs + p volume is convex near every rotation, for each tetrahedron and octahedron by itself. Far from rotations change it to something convex.
The result H is convex on ALL fields, doesn't change under motions, and equals the true springs on every placement in the well. So the induction needs no lattice, no centre and no special treatment of turned bonds; and leaving the well only costs a factor 1 - 1(out), never a large one.
**Least sure of:** "Long terms" in section 4, which is new.

## 1. The cell energy
Cells of fcc: tetrahedra (v = sqrt2/12, share 1/6 of each edge) and octahedra (v = sqrt2/3, share 1/3). Each bond lies in two of each, so the shares add up to 1. y_c = the corners of cell c in space, l_e = lengths, vol_c = signed volume. w1 a small absolute number, p = 2 sqrt2 kappa w1.
  F_c = share sum_e (kappa/2)(l_e - 1)^2 + p (vol_c - v_c),      Psi_c = share sum_e psi(l_e),
psi smooth, psi(1) = 0, psi'(l) = kappa l m(l), with m smooth and nondecreasing,
  m(l) = 1 - 1/l + w1 l + th (l-1)(3 - 1/l) for l >= 1 - w1/4,      m(l) = w1/2 for l <= 1 - w1/2.
So psi(l) = (kappa/2)(l-1)^2 + (kappa w1/3)(l^3-1) + kappa th l(l-1)^2 for l >= 1 - w1/4, th = a small absolute number times w1. Below 1 - w1/2 it is a + b l^2 with b = kappa w1/4.
**Lemma 1.** There are absolute w2 << w1 and a smooth g_c with
- (G1) g_c(Qy + a) = g_c(y) for all rotations Q; invariant under the proper symmetries of the cell, and under reflection of labels and space together.
- (G2) g_c = F_c where dist(y_c, rotations of the regular cell) <= w2.
- (G3) c kappa w1 sum_e (1+l_e)|u_e|^2 <= D^2 g_c[u,u] <= C kappa sum_e (1+l_e)|u_e|^2 for ALL y_c.
- (G4) G_c := g_c - p(vol_c - v_c) >= c(w1) kappa (dist^2 + dist^3)(y_c, rotations) for ALL y_c. (The cube comes from the term with th.)
*Proof.* (i) *F_c near a rotation.* D^2 of the springs is >= c kappa |z|^2, z = part of u orthogonal to the infinitesimal rotations (both cells are rigid). For u = W y with W the matrix of omega x: vol(1+tW) = v(1 + t^2|omega|^2). So p D^2 vol >= 2pv|omega|^2 - Cp|omega||z| - Cp|z|^2, and D^2 F_c >= c kappa w1|u|^2 for w1 small.
D^2 F_c is Lipschitz with C kappa, so this holds up to distance c w1. (ii) *Psi_c.* D^2 psi(|z|) >= min(psi'', psi'/l), psi'/l = kappa m and psi'' = kappa(m + l m') >= kappa m >= c kappa w1(1+l) everywhere, also at l = 0. (iii) *Difference.* vol <= v mean l^3, with equality at rotations (author 1, (1)). So F_c - Psi_c vanishes there with its gradient, and is <= C kappa w1 dist^2 near them. As long as all l_e >= 1 - w1/4 it is kappa w1 times a function that doesn't contain w1, since the springs cancel. This holds for dist <= c w1 with c <= 1/(4 sqrt2).
Put g_c = Psi_c + chi (F_c - Psi_c), chi a cut-off in log dist from w2 to c w1. The terms with derivatives of chi are <= C kappa w1/log(w1/w2), so small against (i) and (ii) if w2/w1 is a small absolute number. (iv) (G4): with phi(l) = psi(l) - (kappa w1/3)(l^3-1), and since p v = share (number of edges)(kappa w1/3),
  G_c = chi (springs) + (1 - chi) [ share sum_e phi(l_e) + p ( v mean l^3 - vol ) ].
phi >= 0, and phi = 0 only at l = 1: at l = 0 it is kappa(w1/3 - w1/4) to first order. (So m must stay below 2 w1/3 down there; b can't be chosen larger at will.) The second term can't be left out: phi alone vanishes at the reflected cell and at the folded octahedron (all edges 1, two opposite corners together, vol = 0). There it is 2pv and pv.
The bracket is 0 only at rotations of the regular cell, by the equality case of vol <= v mean l^3. By compactness, and for large cells by the term with th, G_c >= c w1 kappa (dist^2 + dist^3). []
*For (G1):* the volume of the octahedron is det(d1,d2,d3)/6 with its three diagonals, however it is cut into tetrahedra. A proper symmetry permutes the d_i with signs, with determinant 1.
*Numbers* (another agent's random search, with the unrounded psi and without th; not a proof): cut-off between 0.2 w1 e^(-2) and 0.2 w1; the lowest eigenvalue of D^2 g_c against sum|u_e|^2 was 0.14 kappa w1 for the tetrahedron and 0.29 kappa w1 for the octahedron.

## 2. The identity
Force: -lambda + (kappa/2)(l-1)^2 for |l-1| <= w; infinite for l < 1-w, for 1+w < l < sqrt2 - d and for sqrt2 + d < l < sqrt3 - d; 0 otherwise. **Two widths:** d is a small absolute number, C w <= w2 and C w <= d. (With d = w the identity below is false: the crystal of spacing 1 + 0.9w has all bonds in the well, but second neighbours at a forbidden distance.) D_1 as before, with positions; holes and what is in them belong to D_1. Bulk cells = cells with a corner outside D_1. In a true sample every bulk cell has its edges in the well and vol >= v/2: a cell with all edges near 1 is near the regular one, its mirror image, or (octahedron) a folded one with two opposite corners together and vol near 0. The hard core excludes the mirror image (part 4 v3, 4.3(i)) and the folded one. ("vol > 0" alone wouldn't do.) So the cell is within C w of a rotated regular cell, and (G2) holds.
The bulk cells and the regions of D_1 together cover the torus once. So sum over bulk cells of vol_c = V - sum_P V(P), P = clusters of D_1, V(P) = volume of the region of P, a function of the places and labels of P alone. (Clusters and not connected parts: for two linked dislocation loops the cells that one of them displaces aren't defined by itself. Linked loops always lie in one cluster.) This holds for every field y that has the given places on D_1. Hence
  **true weight = e^(-E(D_1)) e^(-H_0(y)) prod_c (1 - 1(c out)),   H_0 = sum over bulk cells of g_c,**
E(D_1) = energy inside D_1 plus p times (volume of the parts minus v_c of the bulk cells they displace), plus mu times the number of sites they displace, up to a constant: a sum over the clusters P. (The displaced sites matter: a loop of radius rho can add rho^2 of them. mu is chosen so that a site of the bulk counts 0 up to e^(-a_j/32), see part 9, 4.) If no bulk cell is out, all cells have positive orientation, the total degree is 1, so the map is one to one, and the placement is true. Conversely in a true placement no bulk cell is out. "Out" = an edge outside the well or vol < v/2. Now y runs over ALL fields. Expand: A = set of cells that are out, sign (-1)^|A|.
**Defects D = D_1 and A.** No reference placement occurs. With dislocations too: H_0 is a convex function of the places of the bulk particles, whatever the pattern is.

## 3. The exchange lemma for such energies
H = sum g_c + sum h_B, h_B as in (b) of insides-can-be-exchanged-with-small-many-body-terms, functions of the shape. R = radius, L = layer from R to 2R, l = R/N, N = log^7 R, blocks of side l. For a lattice **of spacing 1 + sigma_j** (only its direction and place are free) let x = kappa^(1/2)(y - lattice).
  T(y) = min over lattices of R^(-2) |Pi x|^2 over L.      m_c(y) = (|D y_c| - 10)_+ .
*The spacing must be fixed.* If a stretched layer counted as good, a large hole X in a crystal of spacing 1 + s would gain c kappa s^2 h^3 against a price C(kappa, lambda) h^2, and w_X would be large (Griffith's crack; found by an outside reader). With 1 + sigma_j a stretched layer is bad, and it pays, since G^ in the bulk bound is measured from the same spacing.
*Smooth version for the share f:* -log of the mean of e^(-T) over all these lattices in place of the minimum (it differs by C log(kappa R)), and a smooth convex function in place of ( )_+. The blocks of Pi are cubes tied to X (centred at its centre of mass, along the axes of the lattice), so that there is no fixed grid.
**The layer is good for T_0 if** T <= T_0, and for that lattice, bonds from L to the outside included:
- (g3) sum over B of m_c <= q l^2 for every cube B of side q, 1 <= q <= l;
- (g4) sum over B of |D_e x|^2 <= l^3 log R + T_0 for every block B.
Both are convex conditions. A layer that breaks (g3) costs >= c kappa w1 l^3, as then sum_B m^2 >= l^4/q; that is far more than any n <= C kappa w^2 R^alpha' (alpha' < 1). One that breaks (g4) costs >= c w1 (l^3 log R + T_0) against a trace C l^3, which leaves a fixed fraction of n for T_0 = c_0 n.
**Theorem 2.** Exterior y any field. Z_1 = integral with X inside and a good layer (a share 0 <= f <= 1), Z_id = integral over all perfect fillings, F* = log of the torus of side CR without X, Phi(P) = the old inside on that torus. Then, for R >= r_0, kappa >= kappa_0(w1) and T_0 <= kappa R^2,
  **log Z_1 <= log Z_id + max Phi(P) - F* + C (T_0 + log^C R + log kappa).**      C and r_0 depend on w1 only.
*Proof.* EX = the proof on main; sort by the lattice first (a net: C log(kappa R)). Changes:
(a) *Convexity.* D^2 H >= c w1 sum|D_e v|^2 on all fields, by (G3). No Korn, no set K. The lattice is critical and the only minimum on its torus. (4) of EX holds. Y = mu given (g3), (g4) with half the constants and T(Y) <= log^C R (needed in (d) for each sample), probability >= 1 - R^(-20) by Lemma 2.3 (used with sum_B m^2 and sum_B|D_e x|^2).
(b) *Gain.* On a cell, phi(s) = g_c(X + s delta), delta = Y - X: the energy falls by int phi''(s) min(s, 1-s, lam, 1-lam) ds >= c w1 lam(1-lam) sum_e m^_e |delta_e|^2, m^ = 1 + |X_e| + |Y_e| (unscaled lengths), since the mean of |X + s delta| over 1/4 < s < 3/4 is >= c(|X|+|Y|).
(c) *Cost of varying lam.* zeta = (D lam) w, |zeta| <= C u d^(-1)|w|. As in EX the linear part sees only the difference of two gradients. Cost <= C sum m^_e (|delta_e||zeta_e| + |zeta_e|^2) <= (half the gain) + C sum u d^(-2) m^ |w|^2, where m^ now also contains |zeta_e|. (|zeta||delta||zeta| <= |zeta|^2(|X|+|Y|), so this part goes into the cost, not into the gain.) So (5) of EX holds with
  B_m = E sum u d^(-2) m^ |w|^2,   and it remains to show   **B_m <= sigma A + C (j+1)^4 U,  sigma = C N^(-2) log^10 R.**
*Proof.* For the part m^ <= C this is (6) of EX. Let m be the rest; by (g3) its sum over a cube of side q is <= C q l^2 (for zeta see (d)). In a block write w = Pi w + sum over dyadic q < l of (Pi_q w - Pi_2q w). By Poincare |Pi_q w - Pi_2q w|^2 <= C q^(-1) sum over the cube |Dw|^2, so
  sum m |Pi_q w - Pi_2q w|^2 <= C q l^2 q^(-1) sum|Dw|^2 = C l^2 sum|Dw|^2 for each q. Together C l^2 log^2 R sum|Dw|^2, and l^2 log^2 R/d^2 <= sigma. And sum over a block of m |Pi w|^2 <= C l^3|Pi w|^2: as if m were 1. []
(d) *The new samples stay good.* The threshold rises by 1 in each generation, 10, 11, 12: (|a + zeta| - 11)_+ <= (|a| - 10)_+ + (|zeta| - 1)_+, and m is convex. (|zeta| - 1)_+ <= |zeta|^2, and over a cube of side q (unscaled)  sum|zeta|^2 <= C d^(-2) kappa^(-1) ( q^2 (l^3 log R + T_0) + q^3 l^(-3) R^2 T_0 ) <= q l^2, since T_0 <= kappa R^2. Two generations of samples occur. The second one needs the block means of Y' for every sample; the bound stands in section 4 of EL ("The new samples stay good"). In (g4) T_0 becomes T_0 log^8 R; harmless, since T_0 is divided by kappa R^2 wherever it is used. In (g3) constants at most double.
(e) A_J <= R^C (T_0+1), J = C log R. h_B as in, section 2. The rest of EX word for word. QED

## 4. One step
rho_j = (5M)^j r_0. H_j = sum g_c + sum_(i<j) h_B^(i), with the properties (I_j) of part 9, 1. a_0 = c kappa w1 w^2 (c so small that (B_j) really pays it).
a_(j+1) = g a_j, g = min(2, 1 + s_1 c_0 k/8), s_1 = s_1(w1) = the share of a layer that is paid.
**Distances** are those of the bond graph, since places are only fields.
**Rule.** X in D^(j) is lonely if diam X <= rho_j and dist(X, all other defects) >= M rho_j. Layers between M^(1/2) rho_j and **M rho_j/8**, k = c log M of them. (So the balls of two lonely sets have a distance >= M rho_j/2.) If n(X) < a_(j+1): with share f for the first good layer (T_0 = c_0 n) X is taken out; with the rest it is joined with its k layers. If n(X) >= a_(j+1) nothing happens.
A joined layer of radius q counts in N_rho only for rho >= q. Counting: Lemma 5.1 of EL.
**(R1) An outer surface Gamma,** one connected defect with its places, may be present. It counts as "other defects" and is never taken out. What comes within M rho_j of it stays and is joined to it. So N_(rho_j) <= C|Gamma|/rho_j + C n/a_j. *(C) inside Gamma is used at the last step only,* when rho_j >= diam Gamma. Before, only the torus is used.
**(R2) Holes.** A factor for each hole that depends on the places of the held particles around it, at most e^(-(c lambda/2)|edge|), is part of e^(-E(D_1)). Theorem 2 allows anything there.
**What the step uses: (C_j).** On the torus of side C R and spacing 1 + sigma_j, for H_j with any terms missing or changed near D, and with layers that are bad in any of the three ways: sum over all X with cost in [n, 2n) at one given place of |weight| <= e^(-n/2) Z_id.
**Activity.** w_X(y) = Z_1(X|y)/Z_id(y), y = the field outside the ball, H_j everywhere. By Theorem 2 and (C_j): **|w_X(y)| <= e^(-n/4) for EVERY field y,** as C c_0 <= 1/8 and log^C R + log kappa << n. If y makes the layer bad, w_X(y) = 0.
**Taking out.** Whether the rest contains another lonely set depends on the rest alone. So the X_i form a gas with a hard core only. Suppose first that no term of H_j reaches from one ball to another. Then the integral over everything with X_1, ..., X_m is the integral over perfect fillings of e^(-H_j) prod w_(X_i)(y). The number of X of cost ~ n at a point is <= rho_j^C e^(C n/(kappa w^2)) (patterns: Lemma N3 of EL). So the gas converges and gives exp(-sum h_B^(j)). A cluster of m groups gives B of radius m M rho_j and size <= e^(-m a_j/8).
**Long terms.** Terms h_B^(i), i < j, that reach from one ball to another, or from X through its layers, have radius >= M^(1/2) rho_j, so m >= (5M)^(j-i)/M^(1/2). Their size is e^(-m a_i/16). As a_j = g^(j-i) a_i with g <= 2, this is <= e^(-10 a_j) for large M: far less than the groups themselves.
  Expand them, e^(-h_B) = 1 + (e^(-h_B) - 1), in the integrals with X and in those without. Both are gases: balls joined by such terms. The quotient is again prod w_(X_i) times a convergent gas, whose members have at least one long term and are bounded for every y. So they go into h^(j), with the radius m M rho_j of their union and the size e^(-m a_j/8).
**So for every field y: |h_B^(j)| <= rho_j^C e^(-m a_j/8), B of radius m M rho_j, m = 1, 2, ...**
*Derivatives, order 1 to 4.* If f is not 0, then by (g4) the field at the edge differs from a lattice by at most (kappa R)^C, and so do all forces, in Z_1 and in Z_id (convexity). If f = 0 for all samples, w_X = 0. f is smooth. The derivatives are joint moments of centred forces and of D^k H_j, k <= 4, all bounded by (kappa R)^C. So they are <= (kappa R)^C e^(-n/4) for every y, and those of h_B^(j) <= e^(-m a_j/16). This is (I_(j+1)), 2.
*Convexity:* H_(j+1) is convex with c w1 minus the sum of all these, [P9], 3.
*Symmetry.* h_B^(j) is a function of the shape, the same for every place, direction and mirror image of the lattice.
*Near survivors* terms are missing or changed: at most C N_(rho_j) rho_j^C e^(-a_j/8) in the exponent, for every y.

## 5. The induction
(I_j) -> (B_j) -> (C_j) -> this step -> (I_(j+1)). What (B_j) says, and what each of its constants takes from smaller scales: the-bulk-bound-does-not-get-worse-with-the-scale. Result there: the past enters through one sum, bounded for all j together.

## 6. What failed on the way
- *Bounded second derivatives* (growth l^2 in place of l^3) would make 3 easier, but then (G4) is false for |Dy| > 1/w1, since the volume grows like the cube. So the growth has to be cubic, and 3(c) has to live with it.
