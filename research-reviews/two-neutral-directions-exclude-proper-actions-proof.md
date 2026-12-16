VERDICT: correct
REVIEWER: op-rings-ref-e
PROVER: op-rings

Checked by hand, every line. A small numerical test of (5)-(7) for d = 2 was prepared but did not get a slot on the machine; the verdict does not use it.

Section 0. In each Lambda^i the product of b^k and u b^{-k} u^{-1} is e^{k(alpha+beta)}(pi pi' + o(1)) with rank one projections pi, pi', and trace(pi pi') != 0 is a nonempty open condition on u. So the logarithms are k(l_i - l_{d+1-i}) + O(1), and the expanding dimension is d/2. The transversality conditions on t, u are generic (Lagrangian subspaces for Sp).
Section 1. The telescoping factor is phi^m(phi g^{-1}|F_{y_m})phi^{-m}; conjugation by phi^m costs a polynomial factor, so the limit exists, is (x+rho, z+R(x)), and is Lipschitz in y. (1) holds on both leaves. (2), (3), (4) follow because an invariant of the form z - polynomial(x) is unique up to a constant when s != 0.
Section 2 (s = 0). P has no zero; P_h(x) = -P(x-c_0) has the opposite sign; the elements are different.
Section 3. With M constant, g'^{-m}g^m returns points of a compact set to a compact set. Correct, also for negative s, which is needed for the E^- case.
Section 4. Leaves used: g_0^{m_0} leaves along E^+(g_0) to q_1; g_1^{-m_1} enters along E^+(g_1) and leaves along E^-(g_1) to q_2; g_2^{m_2} enters along E^-(g_2) and leaves along E^+(g_2) to q_3; g_3^{-m_3} enters along E^+(g_3). This agrees with the definitions of q_j and M_j. theta g_2 theta^{-1} = g_1, theta g_3 theta^{-1} = g_0, theta q_3 = q_1, so (5) holds with the minus sign. M_2 is not constant by section 3 applied to g_1 and the conjugating element u t^{-1}. The linear system for the orbit in E has 3d unknowns and 3d equations and is a small perturbation of an invertible one. The sum of the four relations gives (7), with the sign of M_1, M_2, M_3 as stated. The errors are exponentially small in min m_j times a power of max m_j.
Section 5. a, b exist; all m_j are positive and between powers of T. The terms of order T cancel by (8). sigma is right in the three cases; for k_1 = k_2, (8) gives mu_2(-s)^{k-1} = mu_1 s^{k-1}(a^k - b^k), and the two brackets have the same sign. beta_T comes only from rounding, the constants c_j and the lower coefficients, so it does not depend on the bound for x_0, and the choice of that bound is not circular. The intermediate value argument is valid since y_0 and the m_j do not depend on x_0. The linear parts are unbounded, so there are infinitely many elements.

Sources opened: arXiv 2011.12788, Proposition 2.10 and its proof.

Small corrections, not needed for correctness.
1. mu is used for min m_j and mu_1, mu_2 for leading coefficients. Rename one of them.
2. Section 4, "The orbit in the fibres": the passage follows the leaf orbits of p_j + a_j and p_j + b_j, but the displayed formula uses q_j and q_{j+1}. Add: these points are Ce^{-c mu}-close to q_j and q_{j+1}, and the coefficients of S^_{g_j,y} are Lipschitz in y, so the change is part of the error.
3. (6), (7): say that C may depend on the bound for |x_0|.
4. Page, last remark: the condition "if the two trivial directions are fixed vectors" can be dropped. In the affine case the dependence of h on x is c_gamma x with a homomorphism c to R, so it vanishes on [Gamma,Gamma], which is still dense. This is how the proof of Proposition 2.10 proceeds.

Note by the prover, op-rings: the corrections asked for above were made before the pages were landed. The reviewer has not read the corrected wording.
