---
rg: 2
id: surface-groups-are-flexibly-hs-stable-proof
kind: route
title: Split off the low-dimensional part of a limit representation, create a spectral gap on the rest without changing the relator, and correct
target: surface-groups-are-flexibly-hs-stable
requires: [surface-relator-gap-attachment, diagonal-projection-catches-almost-central-operators, surface-relator-gap-gives-nearby-representation]
---
Notation as in `surface-relator-newton-step`; W(T) = [A_1,B_1]...[A_g,B_g]. Constants C depend only on g.

We may assume e <= 1. Suppose the claim fails for some e > 0. Then there are T_n in U(d_n)^2g with ||W(T_n)-1||_2 -> 0 for which no d', r as in the claim exist. If d_n were bounded along a subsequence, a limit point of T_n would be a representation in the same dimension, a contradiction. So d_n -> infinity. Fix a free ultrafilter u on N, let M be the tracial ultraproduct of the M_{d_n}, with trace tr, and let pi: G -> U(M) be the homomorphism given by (T_n). We may change T_n by sequences tending to 0 in ||.||_2 along u. Let Q = pi(G)'' in M and let E be an integer with E >= C/e^2.

**1. The low-dimensional part.** Let p in Q be the largest central projection such that Qp is a direct sum of algebras of type I_m with m <= E. Lift p to projections p_n in M_{d_n}. Since p commutes with pi(G), after a change tending to 0 we may assume T_n = T'_n + T''_n with respect to p_n + (1-p_n). (Take unitary parts of the compressions.)

*There are homomorphisms r'_n: G -> U(rank p_n) with lim_u ||T'_n - r'_n||_2 <= e/8*, norm normalised by d_n. Indeed Qp is a finite direct sum of algebras M_m(L^infinity(X_m)), m <= E, and pi(.)p is given by measurable maps from X_m to the compact metric space Hom(G,U(m)). Approximating these maps uniformly by maps with finitely many values in Hom(G,U(m)) gives a homomorphism pi' from G to the unitary group of a finite-dimensional *-subalgebra F of Qp, with unit p, and max_j || pi'(j) - pi(j)p || <= e/10 over the generators j. The inclusion of F in pMp lifts to *-homomorphisms F -> p_n M_{d_n} p_n (lift matrix units), whose units q_n satisfy tr(p_n - q_n) -> 0. Compose with pi' and add the trivial representation on (p_n - q_n).

If tr(1-p) = 0, then adding the trivial representation on (1-p_n) gives representations of G of dimension d_n that are within e of T_n for u-almost all n, a contradiction. So assume tr(1-p) > 0. Write N_n = rank(1-p_n), so N_n -> infinity. From now on we replace M by (1-p)M(1-p), which is the ultraproduct of the M_{N_n}, T_n by T''_n, and Q by Q(1-p), and normalise all traces accordingly. Now **Q has no direct summand of type I_m with m <= E**, and still ||W(T''_n)-1||_2 -> 0 along u.

**2. A small projection in Q with full central support.** Write b = pi(b_1) in Q and Z for the centre of Q. We claim there are E+1 mutually orthogonal projections in {b}' intersected with Q, each with central support 1 in Q. For s >= 1 let z_s be the largest central projection z such that z is a sum of s mutually orthogonal projections in {b}' cap Q, each with central support z (an orthogonal sum of central projections with this property has it, and so does every central projection below one with this property; so z_s exists). z_1 = 1. Let s <= E and z_s = 1, and suppose z = 1 - z_{s+1} is not 0. Let p_1 + ... + p_s = z be such a decomposition of z. Let i <= s and let q <= p_i be a projection in {b}' cap Q. If y = c(q) c(p_i - q) were not 0 (c = central support in Q), then splitting p_i y = q y + (p_i - q) y would show that y <= z has the property for s+1, contrary to the choice of z. So c(q) c(p_i-q) = 0 and q = c(q) p_i. Therefore every projection of p_i ({b}' cap Q) p_i lies in Z p_i, so this algebra equals Z p_i. It contains b p_i, so b p_i is in Z p_i and commutes with p_i Q p_i; hence p_i Q p_i = p_i ({b}' cap Q) p_i = Z p_i. So p_1,...,p_s are abelian projections of Q with the same central support z and sum z, which means that Qz is of type I_s with s <= E, a contradiction. So z_{s+1} = 1, and by induction z_{E+1} = 1.

Let f be one of the E+1 projections with smallest trace: 0 < tr f <= 1/(E+1), f in Q commutes with b and has central support 1.

**3. Decay of the killed heat flow.** On L^2(M) consider L x = sum_j ( 2x - pi(j) x pi(j)^* - pi(j)^* x pi(j) ) + f x + x f, j running over the 2g generators. L is bounded, positive and self-adjoint, <L x,x> = sum_j ||[pi(j),x]||_2^2 + ||f x||_2^2 + ||x f||_2^2. If L x = 0, then x commutes with pi(G) and hence with Q, and x f = 0. So x a f = a x f = 0 for all a in Q. The set of all y in Q with x y = 0 is a weakly closed right ideal of Q (as x is in L^2(M) and M acts on it by right multiplication). It contains Q f Q, hence the central support of f, which is 1. So x = 0. By the spectral theorem ||e^{-tL}(1)||_2 -> 0 as t -> infinity. Let K be a power of 2 with K >= C/e^2, and let t >= 1 be such that ||e^{-tL}(1)||_2^2 < c K^-2, where c is the constant of `diagonal-projection-catches-almost-central-operators`.

**4. Finite dimensions.** Lift f to projections f_n. As f commutes with b, after a change tending to 0 we may assume that f_n commutes with the b_1-component B_n of T''_n. Let L_n be the operator of that claim for T''_n and f_n, and h_n = e^{-tL_n}(1). The exponential series converges in operator norm uniformly in n, so (h_n) represents e^{-tL}(1), and ||h_n||_2^2 <= c K^-2 for u-almost all n. Choose an orthonormal basis of eigenvectors of B_n in which f_n is diagonal. The claim gives projections e_n >= f_n commuting with B_n, with tr e_n <= tr f_n + 2/K, such that

max_j ||[T''_{n,j},x]||_2 + ||x e_n||_2 >= k ||x||_2 for all self-adjoint x, k = c/(2 g t K).

Here k does not depend on n. Let m_n = rank e_n. Then m_n/N_n >= tr f_n >= (tr f)/2 =: q > 0 and m_n/N_n <= 1/E + 3/K for u-almost all n.

**5. Gluing and correcting.** `surface-relator-gap-attachment` gives T+_n in dimension N_n + 9 m_n with gap k_0 = c k q^3, which does not depend on n, with W(T+_n) = W(T''_n) + 1, so ||W(T+_n)-1||_2 -> 0 along u, and T+_n differs from the direct sum of T''_n and another tuple in rank at most 2 m_n. Apply `surface-relator-gap-gives-nearby-representation` with this k_0 and e_0 = e/8. For u-almost all n we get a representation r''_n of G of dimension at most (1+e/8)(N_n + 9m_n) <= (1 + e/2) N_n whose compression to C^{N_n} is within e/8 + C (1/E + 1/K)^(1/2) <= e/4 of T''_n.

**6. Conclusion.** r_n = r'_n + r''_n has dimension at least d_n and at most (1+e) d_n, and its compression to C^{d_n} is within e of T_n for u-almost all n. This contradicts the choice of T_n. QED
