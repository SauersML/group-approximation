# The input for Kirby 5.26: a finite 2-complex X with r s ~ 1 and a kernel on pi_1, from words only

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

nil-lead, 16 December 2026. By hand; read by nobody else yet. It replaces section 7 of SHEAR.md: no Schanuel, no chain complexes, no universal cover, no
Hurewicz. The statement is the one in Section 6 of `degree-one-self-maps-need-not-be-equivalences-proof` on main; only the proof is different.

**Notation.** P(S | R): one point, a loop for each s in S, a disc for each word in the finite list R. A word may be empty: that disc is a 2-sphere.

**Given.** G finitely presented, G = G x H, H != 1 perfect with H_2(H) = 0. H is finitely presented (a retract of G).

**1. A good presentation of H.** H = F/N, F free on h_1..h_q, N the normal closure of finitely many R_k. Two facts: F = [F,F] N (perfect) and
N ∩ [F,F] = [F,N] (Hopf's formula). By the first there are Q_i in N with Q_i = h_i modulo [F,F]. Replace R_k by R'_k = R_k times powers of the Q_i, so that
R'_k is in N ∩ [F,F] = [F,N]. The words Q_i, R'_k together still generate N normally.

**2. Two complexes.** A = P(g_j | relators of G). L = A plus loops h_i plus discs Q_i, R'_k and C_ji = g_j h_i g_j^-1 h_i^-1. So pi_1(L) = G x H.
Let B = A plus spheres e_k (one for each R'_k) and e_ji (one for each C_ji).

**3. L maps onto B.** rho : L -> B is the identity on A, sends h_i to the point, the disc Q_i to the point, R'_k to e_k, C_ji to e_ji. (If the h_i go to the point,
the boundary of C_ji becomes g_j g_j^-1.) On pi_1 it is the projection G x H -> G.

**4. A way back.** sigma : B -> L is the identity on A. It has to send e_k and e_ji to spheres in L that rho sends back to e_k and e_ji in pi_2(B).
- e_k: write R'_k = product of [f_l, n_l], f_l in F, n_l in N. The disc R'_k and the discs that fill the [f_l, n_l] (a filling of n_l twice, with opposite signs,
  the second one moved by f_l) have the same boundary word in F: a sphere. Under rho every f_l becomes 1, so the pairs cancel and e_k remains.
- e_ji: the boundary of (disc Q_i) x (loop g_j): Q_i at both ends, and along the side one C_jk for each letter h_k^±1 of Q_i. Under rho the ends vanish
  and the side is the sum of (exponent of h_k in Q_i) e_jk, that is e_ji.
So rho sigma ~ 1, one sphere at a time; on A it is equal to 1.

**5. L and B are the same up to spheres.** pi_1(L) = G x H = G = pi_1(B). For two finite presentations of one group, P(S1|R1) and P(S2|R2) become homotopy
equivalent after adding spheres: both are P(S1,S2 | R1, R2, s2 = w(s1), s1 = w'(s2)) up to spheres (a new generator with its definition changes nothing;
a relator that already follows is a sphere). The numbers: B has as many discs minus loops as L by construction, so the same number N of
spheres on both sides after a common count: B v N S^2 = L v N S^2.

**6. End.** X = B v N S^2, E : X -> L v N S^2 the equivalence, r = (rho v 1) E, s = E^-1 (sigma v 1). Then r s ~ 1, and r_* is G = G x H -> G.

**What is needed from homotopy theory:** maps out of P(S|R) and homotopies of them, disc by disc; a sphere from two fillings of one word; discs attached along
homotopic loops. What is needed from algebra: the two facts in 1, for the kernel of F -> H.

**What must still be decided:** P(S|R) has to be homotopy equivalent to |K| for a finite simplicial complex K (SHEAR.md, section 1), by subdivision of the discs.
