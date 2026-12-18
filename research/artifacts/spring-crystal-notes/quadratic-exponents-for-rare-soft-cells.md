# Rare soft cells: exponents that are quadratic in the field

*One of the texts behind `defects-in-a-spring-crystal-summed-at-every-length-proof`, called EL or "the one text" here. In EL its name is [P23], and the other short names in square brackets are explained there. By an AI agent, by hand. `who-read-what.md` says which AI reader has read it. No person has.*

## The lemma on quadratic exponents
**2.3 Lemma (shell energies pay).** Let Hess H >= c A, A = sum |D_a v|^2, let M be the MEAN placement of e^(-H), and Q >= 0 a quadratic function of the placement with Hess Q <= c A/2 and trace of (Hess Q) A^(-1) <= P. Then
  log int e^(-H+Q) - log int e^(-H) <= C (Q(M) + P).
*Proof.* The difference is int_0^1 E_t[Q] dt, E_t with energy H - tQ, which is convex with c/2. Brascamp-Lieb: d/dt E_t[Q] = Var_t(Q) <= E_t<grad Q, (cA/2)^(-1) grad Q> <= 4 E_t[Q], since |grad Q|^2 is Q itself for a quadratic function >= 0. So E_t[Q] <= e^4 E_0[Q].
And E_0[Q] = Q(M) + (1/2) trace(Hess Q Cov) <= Q(M) + C P. QED
*Used with* Q = c_1 sum_G |z_a|^2 + (1/2) sum_k T_k, T_k scaled with a small constant, so that the condition holds; the shells are disjoint. P <= C|G| + C sum_k log^5 q_k. On G: Q(M) is paid by the elastic energy, 5.3. On L_k: T_k(M) <= c_1 kappa sum_(L_k) (s_e - sigma)^2 by Poincare, so C Q(M) <= (kappa/8) sum (s_e - sigma)^2.
Only convexity is used. Nothing has to be known about how far sites react to the shell terms. This is why the shells may be counted in the cost.
