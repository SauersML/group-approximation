VERDICT: correct
REVIEWER: op-rings-ref-c
PROVER: op-rings

The proof is correct. One illustrating sentence in the claim file is false as written and must be changed (see "To correct").

What I checked, by hand:

- Reduction. From bKb^{-1} in K one gets K in b^{-1}Kb, so the chain increases and its union K_1 satisfies bK_1b^{-1} = K_1. The hypothesis "b does not commute with K" passes to K_1.
- Sides. The proof uses ba = s(a)b + d(a), left coefficients, T = sum Kb^i. This is the convention of Bell and Goncalves (x.a = s(a)x + d(a)), so T is K[x;s,d] when the powers are left independent. s is an automorphism after the reduction, so the ring is an Ore domain on both sides and its fraction ring lies in D. It is not commutative because (s,d) is not (1,0).
- Dependent case. Left multiplication by b maps sum_{i<m} Kb^i into sum_{i<=m} Kb^i, which is the same space. Right multiplications t -> tu are left K-linear, injective, hence onto; every nonzero u has a left inverse, so T is a division ring. u -> (t -> tu) reverses products, so T^op embeds in M_m(K); the reversed standard identity is again the standard identity up to sign. Kaplansky applies (a division ring is primitive). T contains b and K, so it is not commutative.
- Consequence 1. A derivation that vanishes on k and maps a into k(a) maps k[a], and by the quotient rule k(a), into k(a).
- Consequence 2. L tensor D^op is simple (D^op is central simple over k, also in infinite dimension) and of finite dimension over D^op, hence Artinian. The two module structures on D^n have the same D-dimension, so they are isomorphic by a matrix P with P phi(a) = psi(a) P. I multiplied out the 2 by 2 case: lower row ra = ar, sa = as; upper row pa = ap + d(a)r and qa = aq + d(a)s; b = p r^{-1} (or q s^{-1} if r = 0) gives ba - ab = d(a), and b is not 0 because d is not 0. A finite inseparable extension has a nonzero derivation into itself (its module of differentials is not 0).
- Consequence 3. k(z) contains all powers of z, so it is a splitting field of x^n - 1.

Quoted theorems. Part 2 of the known cases is Theorem 1.1 of arXiv 1812.01698, word for word with the same hypotheses. Part 1 is quoted there (introduction) and in arXiv 1304.1856. I did not referee the proofs of these theorems.

To correct

1. Claim file, consequence 1: "bab^{-1} = a^2 ... impossible" is false for a = 1 (and for a = 0): then a and b commute and the equation holds. Write "bab^{-1} = a^2 with a not 0 or 1". The other two examples are right.
2. Credit. Consequence 3 is known: it is Corollary 3.4 in Goncalves and Mandel, who take it from Goncalves 1984, for subnormal subgroups. I read this in their preprint of September 1984 (repositorio.usp.br, item 000316696), not in the printed version. The same paper has: Theorem 3.3 (nontrivial automorphism of k(a), as the claim says), Proposition 3.6 (a noncentral, a^p central, p the characteristic) and Proposition 3.7 (a noncentral of degree 2). The claim should name these.

Suggestions

3. Consequence 3: an element of finite order in characteristic p has order prime to p, since z^p = 1 gives (z-1)^p = 0. So x^n - 1 is separable and the case "not separable" never occurs.
4. Consequence 2 does not need the theorem of Bell and Goncalves. In the automorphism case s has finite order d on L, so b^d is central in T and T is finite over k[b^d]. In the derivation case the maps d, d^p, d^{p^2}, ... lie in the finite-dimensional k-space Der_k(L), so sum c_i d^{p^i} = 0 with some c_i in k, not all 0. Then z = sum c_i b^{p^i} is central in T, and T is finite over k[z]. In both cases T satisfies a polynomial identity and part 1 is enough. This makes the main result on degrees up to 4 depend only on part 1.
