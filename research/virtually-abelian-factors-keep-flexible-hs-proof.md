---
rg: 2
id: virtually-abelian-factors-keep-flexible-hs-proof
kind: route
title: Replace the virtually abelian factor by one with finite-dimensional image, without leaving its von Neumann algebra
target: virtually-abelian-factors-keep-flexible-hs-stability
requires: []
---
**0. Two remarks.** *(a)* Let r: H -> U(D) be a homomorphism, p the projection onto C^d in C^D, D/d -> 1, and suppose that p r(x) p is asymptotically equal to a unitary of C^d in ||.||_2 for x in a set of generators and their inverses. Then ||(1-p) r(x) p||_2^2 = 1 - ||p r(x) p||_2^2 -> 0, so p r(xy) p - p r(x) p r(y) p -> 0. So it is enough to check the condition in the definition on generators. *(b)* By a diagonal argument the definition for a finitely generated group H with finite generating set S_H is equivalent to: for every e > 0 there are a finite set T in H and D > 0 such that for every d and every map s: H -> U(d) with ||s(gh) - s(g)s(h)||_2 <= D for g, h in T there is a homomorphism r: H -> U(d'), d <= d' <= (1+e)d, with ||p r(x) p - s(x)||_2 <= e for x in S_H.

Let S_G, S_B be finite generating sets. If the claim fails, then by (b) there are e in (0,1] and maps s_n: G x B -> U(d_n), asymptotically multiplicative, such that for no n is there a homomorphism r of G x B into U(d'), d_n <= d' <= (1+e)d_n, with ||p r(x) p - s_n(x)||_2 <= e for x in S_G and S_B. If (d_n) had a bounded subsequence, a limit point of the s_n on a subsequence of constant dimension would be a homomorphism within e of some s_n. So d_n -> infinity. Let M be the tracial ultraproduct of the M_{d_n} along a free ultrafilter u and pi: G x B -> U(M) the homomorphism given by (s_n).

**1. The factor B.** Let k be the index of an abelian normal subgroup of finite index in B. Every irreducible unitary representation of B on a Hilbert space has dimension at most k. So C*(B) satisfies the standard polynomial identity of degree 2k (Amitsur and Levitzki), and so does its image under pi and the strong closure N = pi(B)'' (Kaplansky's density theorem; multiplication is strongly continuous on bounded sets). So N is a direct sum of algebras M_m(L^infinity(X_m)), m <= k, with standard probability spaces X_m (or X_m empty), and pi restricted to B is given by measurable maps from X_m to Hom(B,U(m)). This is a compact metrisable space. Let e_1 > 0. Approximating these maps uniformly on S_B by measurable maps with finitely many values in Hom(B,U(m)), we get a finite-dimensional *-subalgebra F of N with the unit of N, and a homomorphism pi': B -> U(F), such that ||pi'(b) - pi(b)|| <= e_1 for b in S_B.

**2. The factor G.** pi(G) commutes with N, hence with F. Let F be the direct sum of M_{k_i}(C), i = 1,...,r, let q_i be a minimal projection of the i-th summand, and pi'_i: B -> U(k_i) the components of pi'. Matrix units of F lift: for u-almost all n there is a decomposition

C^{d_n} = ( C^{k_1} (x) C^{l_1} ) + ... + ( C^{k_r} (x) C^{l_r} ) + C^{o}, l_i = l_i(n), o = o(n), o/d_n -> 0 along u,

such that the action of F on the first r summands represents the inclusion of F in M. The map y -> (y q_1,...,y q_r) is an isomorphism of F' cap M onto the direct sum of the q_i M q_i, and q_i M q_i is the ultraproduct of the M_{l_i(n)}, where l_i(n)/d_n -> tr q_i > 0. For g in G lift pi(g) q_i to unitaries s_{i,n}(g) in U(l_i(n)). For each i these are asymptotically multiplicative along u, and

(2.1) the sum over i of 1 (x) s_{i,n}(g), plus the identity on C^o, represents pi(g).

By 0(b) for G, for u-almost all n there are homomorphisms r_{i,n}: G -> U(l'_i), l_i <= l'_i <= (1+e_1) l_i, whose compressions are within e_1 of s_{i,n} on S_G.

**3. Conclusion.** Let r_n be the direct sum over i of the representations (g,b) -> pi'_i(b) (x) r_{i,n}(g) of G x B on C^{k_i} (x) C^{l'_i}, and of the trivial representation on C^o. Its dimension is between d_n and (1+e_1) d_n. For g in S_G its compression to C^{d_n} is within e_1 of the operator in (2.1), whose distance to s_n(g) tends to 0 along u. For b in S_B its compression represents pi'(b), which is within e_1 of pi(b). So for u-almost all n the compression is within 2 e_1 of s_n on S_G and S_B. For e_1 < e/2 this contradicts the choice of the s_n. QED
