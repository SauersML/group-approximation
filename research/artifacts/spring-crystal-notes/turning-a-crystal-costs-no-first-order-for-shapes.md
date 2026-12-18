# The turning identity for energies made of local functions of the shape

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [TI], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

**Idea.** K treats bonds. But its identity uses only two things: each term is a function of the shape of a small set, and it doesn't change under rotations. So cells and the terms h_B enter in the same way. What a set B adds is its size, and that is paid by the tiny weight of h_B.
**And one consequence for the constants: w1 may be an absolute number after all** (section 4).
**Least sure of:** section 3. It says that the sums of K, C4, stay the same row by row. I compared the legs, I didn't do the sums again.

## 1. Setting
B = finite sets of sites: the bonds or cells, and the balls of the terms h_B. rho_B = diam B + 1. For each B a function Phi_B of the shape (the places y_x, x in B, up to shifts), with
- *rotations:* Phi_B(R Z) = Phi_B(Z);
- *symmetry:* the family is carried into itself by the lattice group, inversions included;
- *size:* derivatives of order 1 to 4 are at most eta_B, in units in which the springs have size 1; **sum over the B that contain a given site of eta_B rho_B^C0 <= C,** and <= delta(tau) for the part from the h_B.
For h_B: eta_B = (kappa rho_B)^C exp(-c kappa w^2 rho_B^alpha'), so the last condition holds for large kappa. All derivatives are joint cumulants with centred forces (a derivative of the logarithm of an integral is a joint cumulant of derivatives of the energy), so order 4 is as good as order 3.
N = reference, R(x) its direction, a rotation at each site. eps_a = strain at a + |D_a R|. For each B let R_B = the rotation nearest to the mean of R over B, and N_B = R_B(Lambda_B + S_B). Then |R(x) - R_B| and |S_B| are <= eps_B := sum of eps_a over the bonds in the ball around B of radius rho_B.
*No cut-off.* In H the term is Phi_B( Lambda_B + S_B + R_B^(-1) v ), v = y - N, with the true Phi_B. For the h_B the sizes above hold for every field. For cells they hold with a power of 1 + (longest edge), which has all moments (the factor itself for the second derivative), and the second derivative is near that at Lambda_B but for a small part of the motion ([NC]).

## 2. The identity
Path as in K, C1: R_th(x) from a constant rotation to R(x), W = R_th' R_th^(-1) on the sites. For B in the same way R_(th,B), W_B, and th S_B for the strain. H_th = sum of the terms, + (s/2)|v|^2 + a linear term chosen so that E v = 0.
The field Xi(v)_x = W(x) v_x has no divergence, and Xi|v_i|^2 = Xi|v|^2 = 0. So Cov_th(|v_i|^2, Xi H_th) = 0. And
  d/dth Phi_B = - sum_x d_x Phi_B.(W_B v_x) + P_B,     Xi Phi_B = sum_x d_x Phi_B.(W(x) v_x),
P_B = the change with the strain th S_B. Add the two:
  **Cov_th(|v_i|^2, dH_th/dth) = sum_B Cov_th(|v_i|^2, Q_B),     Q_B = sum_x d_x Phi_B.( (W(x) - W_B) v_x ) + P_B,**                 (1)
up to linear terms, which the hats of K, C3 remove. For a bond this is K, C2.
*Q_B has the same shape as Q_a.* Write v_x = vbar_B + (v_x - vbar_B). Then
  Q_B = F_B . vbar_B + (a function of the shape of v on B),     F_B = sum_x (W(x) - W_B)^T d_x Phi_B.
Both are <= eps_B eta_B rho_B^C in size, with their derivatives. The only leg without a difference D is vbar_B. Its factor F_B is a function of the shape, and once the linear part (E F_B).vbar_B is taken off, it has mean 0. This is what K needs there ("factor U_a', E U_a' = 0").

## 3. Second order
**Claim.** sum_i |second order| <= C rho^(3/2+tau) sum_a eps_a^2, as in K, C4, and so C sum_a eps_a^2 after summing over all lengths.
*Reason, by the places where K uses bonds.*
- *Kernels (Lemma 1).* Hess H_th = A + s + D* m D. m has entries between two bonds of the same B, of size <= (w + 1) eta_B for h_B and <= C w for cells at the reference. For the true energy m is at most c delta but for a small part of the motion, and there at most C (1 + longest edge); that is what the Theorem of [NC] asks for. Within B a weight (1 + sqrt t + |a-b|)^sigma changes by at most rho_B^C. The Theorem of [NC] gives the kernels in every moment, and its section 5 has the terms h_B. C6 isn't used.
- *Lemma 2 for the source Q_B.* It is local at B. All sizes of C3 hold with h = distance to B, times eps_B eta_B rho_B^C: 1 + dist(x,B) >= (1 + |x-a|)/(2 rho_B) for each a in B, so every power of the distance to a costs a power of rho_B.
- *The factors "lam sum_e"* come from D^3H. Now they are sums over B with three legs in B. Compare all three with one bond e of B: factor rho_B^C, and the sum over the B at e is <= C by the size condition.
- *The rows of C4.* Each is a sum over positions of products of such powers. With a replaced by B and c by B', each row is at most its value for one bond a in B and one bond c in B', times eps_B eps_B' (eta_B rho_B^C)(eta_B' rho_B'^C). The row "leg without D" is covered by the mean 0 of F_B; its second use of Helffer and Sjoestrand has D^2 Phi_B in place of U_a''.
- *Schur.* As in K, with sum_B eta_B rho_B^C eps_B^2 <= C sum_a eps_a^2, by Cauchy and Schwarz and the size condition.
Four derivatives are enough: Q_B contains one, D^2 Q_B three, and one more comes from grad^2 V_K.

## 4. The volume part, and why w1 is absolute
Cells: Phi_c = (1/4) springs + kappa w1 vol. The part from the volume is of size w1 against the springs. One might ask for w1 <= delta(tau), so that it is a small change of A. **That isn't needed.**
- *Constant direction.* sum over the cells of vol(R(Lambda + z)) doesn't depend on z, for z of finite support. So all its derivatives vanish: sum_c D^2 vol(R Lambda_c)[D_c z, D_c z] = 0. The volume part drops out of A exactly, whatever w1 is.
- *Changing direction.* Its second derivative is D* b(R(x)) D with D* b(R) D = 0 for constant R. In K, C6, one freezes R at a point. The frozen operator is that of the springs alone, and the rest is a commutator with b(R(.)) - b(R(x)), of size (mean oscillation of R) <= C w.
- *Away from N.* The second derivative is within C delta of that at N but for a small part of the motion, and the Theorem of [NC] needs no more.
So everything that must be small against delta(tau) is of size w, not w1. **Order of the constants:** w1 absolute; then all constants of ellipticity, c_0, s_1, gamma; K, M, alpha'; tau, delta(tau); **w**; kappa; lambda. Constants that depend on w1 do no harm anywhere.
*What this settles:* point 5 in section 4 of an earlier note is wrong. gamma may depend on w1, so Psi can be used there, and no lattice has to be chosen for it. The same for the constant s_1 of lonely groups.

## 5. First order
*Turning.* To first order in eps, and in the frame of a, Q_B is linear in the differences W(x) - W_B. Write them as sums of D_a W along paths in B, averaged over the symmetries of B. In the crystal sum the covariance over all B that contain a, and over all i. The result is sum_a g_a.D_a W, g_a a fixed vector.
The inversion in the middle of a carries the lattice, the family of all B and |v_i|^2 into themselves. It leaves W (an antisymmetric matrix) as it is, and changes the sign of D_a W. So g_a = 0. As in K, C5, the terms of i and of its mirror image cancel in pairs. Only the border is left, with its size there, times eta_B rho_B^C.
*Stretch.* By the symmetry of the lattice the sum over i and B is gamma_tot sum_a (l_a - 1 - sigma) up to second order. With reader 8's remark (all first-order terms together depend on M only) this fixes sigma: kappa sigma = gamma_tot.
*For a set B larger than a cell one more thing has to drop out.* The shape S_B, seen in the frame R_B, contains not only the strain, but also (R_B^(-1)R_a - 1)a for the bonds a in B: the direction changes inside B. This is of first order in DR, and if it stayed, it would sum to a volume, with the tiny factor of h_B. The reason why it doesn't stay is the one above for the turning. Write R_B^(-1)R_a - 1 as a sum of D_bR along paths in B, averaged over the symmetries of B. In the sum over all B, and over i, it is sum_b g'_b.D_bR with fixed g'_b, and the inversion in the middle of b gives g'_b = 0. At the border it is as for the turning. Cells don't need this: their energy is a function of the lengths of their edges, and a length knows no frame. (Reader 5, review-42.)

## 6. What isn't covered
- Sets B near D\*. They belong to the near sites, one by one.
- *(Out of date: there is no cut-off and there are no such terms.)* Terms h'_B that depend on N too, through the cut-off. For the sections above they need two derivatives in N, with bounds like eta_B. Here is a way to have none of them for the wall: take the cells that leave the well by chance out with the energy Psi, which doesn't know N, *before* the cut-off is introduced. Then h_B is a function of the shape of y alone. The terms h'_B from the cut-off itself, exp(H^c - Psi) - 1, remain.
- The sums of C4 themselves: author 4, read by two agents for bonds.
